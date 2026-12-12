/-
  The static well-formedness pass of the ENTRY POINTS (owner ruling
  2026-12-12; docs/BUGS.md BUG-042, BUG-043).

  `evalOpt` is dynamic: it looks only at the subterm it is evaluating. ACL2
  TRANSLATES a form before it evaluates it (`translate11`,
  `acl2/translate.lisp`), and translation fails if any part of the form is
  not a term, whether or not evaluation would reach it. A form typed at
  `eval` / `eval-in`, or a `defun` body read from a `.lisp` book, has not
  been through ACL2's translate, so without this pass a non-term gets a
  value wherever the offending part is not evaluated.

  `EntryTerm.vars` is the ONE check. It walks the whole form once, refuses
  what ACL2's translate refuses on the forms of the entry language, and
  returns the form's free variables. It asks the evaluator's own notions:
  `legalVariable` for a bare symbol, `lamFormals?` for a lambda's formals,
  the world and `callBuiltinSym` for a call; `letBindersOk` (here) for the
  binders of a `let`. It never changes the form.

  `EntryTerm.translate` then does the one thing ACL2's translate does to a
  checked form of this language that changes it: a `let`, a `let*` and a
  lambda application become CLOSED lambda applications (`translate11-let`,
  `make-lambda-term`). The evaluator has no `LET` (owner ruling 2026-12-12:
  it reads translated terms, as ACL2's own evaluator does), so what is
  evaluated, and what `World.step` stores as a `defun` body, is the
  translation.

  Terms from a proof log are NOT checked here: ACL2 translated them before
  logging them, and they are not surface terms (a translated theorem may
  bind a variable it does not use, and logged ground-zero bodies call ACL2
  primitives the evaluator does not model: `docs/DECISIONS.md`, 2026-12-12).
-/
import ACL2Lean.EvalOpt

namespace ACL2

namespace EntryTerm

/-- What a term may CALL: the definitions of a world, and the functions of
    the `defun` (or `mutual-recursion` clique) being admitted, each with its
    number of formals. ACL2 translates a `defun` body in a world that knows
    the names being introduced and nothing later: a recursive call is a
    term, a forward reference is not ("The symbol G6 … has neither a
    function nor macro definition"; observed 2026-12-12). -/
structure Scope where
  world : World
  defining : List (Symbol × Nat) := []
  /-- Is the term typed at the prompt (as opposed to being a `defun`
      body)? There the name of every stobj the world declares denotes the
      stobj (`trans-eval0` translates with all stobjs known); in a `defun`
      body a user stobj that is not declared `:stobjs` is an ordinary
      variable (`(defstobj st fld)` then `(defun f (st) st)` is admitted;
      observed 2026-12-12). -/
  atPrompt : Bool := false

/-- Does the variable `s` name a SINGLE-THREADED OBJECT in this scope:
    `STATE`, or at the prompt a stobj the world declares? The evaluator has
    no stobjs, and ACL2 does not treat such a name as an ordinary variable:
    `(let ((state '1)) state)` is rejected ("The ordinary object '1 is being
    used where the single-threaded object STATE was expected"), as are
    `(cons state '1)` ("A single-threaded object, namely STATE, is being
    used where an ordinary object is expected") and `(defun f (state)
    state)`; alone at the prompt, `state` prints `<state>` (each observed
    2026-12-12). So every occurrence of such a name as a variable is
    refused: mostly ACL2's own refusal, and otherwise a use of stobjs,
    which are not modelled (BUG-044). -/
def Scope.stobj (sc : Scope) (s : Symbol) : Bool :=
  s.isNamed "STATE" || (sc.atPrompt && sc.world.stobjs.contains s)

/-- `n` arguments, in words. -/
private def argCount (n : Nat) : String :=
  if n = 1 then "1 argument" else s!"{n} arguments"

/-- Why `(s a₁ … aₙ)` is not a call the evaluator has a meaning for, if it
    is not. The order is the evaluator's (`evalOptStep`): a definition
    (here: one being admitted, then the world's) is asked first, a builtin
    otherwise. ACL2 (`translate11`, the `arity` arms): "CAR takes 1
    argument but in the call (CAR '1 '2) it is given 2 arguments", "The
    symbol FOO … has neither a function nor macro definition".

    A builtin has no arity table: `callBuiltin` matches on the name and the
    SHAPE of the argument list, and every arm but its last ("no such
    builtin at this shape") returns `some`, so whether `n` arguments are
    accepted is asked of `callBuiltinSym` itself, on `n` placeholder
    arguments. (`LIST` accepts any number.)

    There is no macro expansion on this path: a book's `defmacro` is stored
    by `World.step` and never read, and `and`, `or`, `cond`, … have no
    definition here, so a call of one is refused as any undefined function
    is (BUG-044; ACL2 expands it). `LIST`, `+`, `-`, `*`, `1+` and `1-`,
    macros in ACL2, are builtins of the evaluator at the arities
    `callBuiltin` lists. -/
def callRefusal? (sc : Scope) (s : Symbol) (n : Nat) : Option String :=
  let wrong (k : Nat) : Option String :=
    if k = n then none
    else some s!"{repr s} takes {argCount k} but is given {argCount n}"
  match sc.defining.lookup s with
  | some k => wrong k
  | none =>
      match sc.world.defs.get? s with
      | some (formals, _) => wrong formals.length
      | none =>
          if (callBuiltinSym s (List.replicate n SExpr.nil)).isSome then none
          else if s.package = "ACL2" && builtinNames.contains s.name then
            some s!"the evaluator's {s.name} is not a function of {argCount n}"
          else
            some s!"the symbol {repr s} has no definition in the world and is not a \
                    function the evaluator models"

/-- Add a variable to a set of variables. -/
def addVar (s : Symbol) (acc : List Symbol) : List Symbol :=
  if acc.contains s then acc else s :: acc

/-- Are the binders of a surface `let` (`sequential = false`) or `let*`
    (`sequential = true`) acceptable? Each binding must be a `(var value)`
    pair whose `var` is a legal variable (`legalVariable`); in a `let` no
    variable may occur twice (ACL2 rejects it; observed 2026-12-11), while
    `let*` may rebind (it is nested `let`s). (Until 2026-12-12 this was the
    evaluator's own check, in its `LET` arm.) -/
def letBindersOk (sequential : Bool) (bList : List SExpr) : Bool :=
  match bList.mapM (fun b =>
    match b.toList? with
    | some [.atom (.symbol var), _] => some var
    | _ => none) with
  | some vars => vars.all legalVariable && (sequential || decide vars.Nodup)
  | none => false

/-- The variables bound by a checked binder list `((v₁ e₁) … (vₙ eₙ))`. -/
def boundVars : SExpr → List Symbol
  | .cons (.cons (.atom (.symbol v)) _) rest => v :: boundVars rest
  | .cons _ rest => boundVars rest
  | .nil => []
  | .atom _ => []

/-- The message for a bound variable that its body does not use. ACL2:
    "The variable X is not used in the body of the LET expression that
    binds X. But X is not declared IGNOREd or IGNORABLE" (`translate11-let`;
    `:ignore-ok` is `nil` by default). A lambda application is read as a
    `LET`, and `LET*` as nested `LET`s, so the rule covers all three. -/
private def unusedMsg (unused : List Symbol) (form : SExpr) : String :=
  s!"the variable {unused.map (·.name)} is bound but not used in the body, in {repr form} \
     (ACL2 rejects a LET, LET* or lambda whose bound variable is unused and not declared \
     ignored; declarations are not modelled)"

mutual

/-- THE CHECK. `vars sc form acc` is `acc` extended by the free variables
    of `form`, or the reason `form` is not a term. Each case is one that
    `translate11` (`acl2/translate.lisp`) branches on, for the forms of
    the entry language (what `evalOptStep` accepts, and `let` / `let*`):

    * an atom: `nil`, a number, string, character or keyword is a constant;
      a symbol is a variable if `legalVariable`, the constant `T` if it is
      `T`, and otherwise refused ("The symbol PI is being used as a
      variable or constant symbol but does not have the proper syntax"; a
      `*c*` name: `defconst` is not modelled). A variable that names a
      stobj (`Scope.stobj`: `state`) is refused wherever it is read, bound
      or not; a binder of one that does not read it falls to the
      unused-variable rule;
    * `(quote x)`: exactly one argument ("The proper form of a quoted
      constant is (quote x)");
    * `(if c t e)`: exactly three arguments, each a term (`IF` is a function
      of arity 3 to translate);
    * `(let ((v e) …) body)`: the binders a list of doublets of distinct
      legal variables (`letBindersOk`), each `e` a term in the OUTER scope,
      `body` a term, every `v` used in `body`. Exactly one body form:
      declarations are not modelled;
    * `(let* ((v e) …) body)`: ACL2's macro for nested `LET`s, one per
      binding, so a variable may be rebound, each `e` sees the earlier
      bindings, and each `v` must be used in what follows it;
    * `((lambda (v …) body) a …)`: formals distinct legal variables
      (`lamFormals?`), as many actuals as formals, and then as the `LET` it
      is read as;
    * `(f a …)`: `f` a symbol with a definition or a builtin of that many
      arguments (`callRefusal?`), the arguments a proper list of terms
      ("Function (and macro) applications in ACL2 must end in NIL");
    * anything else is refused ("… must begin with a symbol or LAMBDA
      expression").

    The result is a SET (its order means nothing). -/
def vars (sc : Scope) : SExpr → List Symbol → Except String (List Symbol)
  | .nil, acc => pure acc
  | .atom (.number _), acc => pure acc
  | .atom (.string _), acc => pure acc
  | .atom (.keyword _), acc => pure acc
  | .atom (.char _), acc => pure acc
  | .atom (.symbol s), acc =>
      if sc.stobj s then
        throw s!"{repr s} names a single-threaded object, not an ordinary variable \
                 (stobjs are not modelled)"
      else if legalVariable s then pure (addVar s acc)
      else if s.isNamed "T" then pure acc
      else throw s!"the symbol {repr s} is neither a legal variable nor a constant the \
                    evaluator has (it has the syntax of a constant, is a lambda keyword, or \
                    is one of the Common Lisp specials and constants)"
  | .cons (.atom (.symbol s)) argsE, acc =>
      let form := SExpr.cons (.atom (.symbol s)) argsE
      if s.isNamed "QUOTE" then
        match argsE with
        | .cons _ .nil => pure acc
        | _ => throw s!"the proper form of a quoted constant is (quote x), but {repr form} is \
                        not of this form"
      else if s.isNamed "IF" then
        match argsE with
        | .cons c (.cons t (.cons e .nil)) => do
            let acc ← vars sc c acc
            let acc ← vars sc t acc
            vars sc e acc
        | _ => throw s!"IF takes 3 arguments, in {repr form}"
      else if s.isNamed "LET" || s.isNamed "LET*" then
        match argsE with
        | .cons bindings (.cons body .nil) =>
            match bindings.toList? with
            | some bList =>
                if letBindersOk (s.isNamed "LET*") bList then do
                  let bodyVars ← vars sc body []
                  if s.isNamed "LET*" then
                    let inner ← letStarVars sc form bindings bodyVars
                    pure (inner.foldl (fun a v => addVar v a) acc)
                  else
                    let bound := boundVars bindings
                    let unused := bound.filter (fun v => !bodyVars.contains v)
                    if unused.isEmpty then do
                      let acc ← letVals sc form bindings acc
                      pure ((bodyVars.filter (fun v => !bound.contains v)).foldl
                        (fun a v => addVar v a) acc)
                    else throw (unusedMsg unused form)
                else throw s!"the bindings of {repr form} are not a list of (variable value) \
                              pairs whose variables are legal variables\
                              {if s.isNamed "LET*" then "" else ", none bound twice"}"
            | none => throw s!"the bindings of {repr form} are not a list"
        | _ => throw s!"the proper form of a {s.name} is ({s.name} bindings body), but \
                        {repr form} is not of this form (declarations are not modelled)"
      else
        match argsE.toList? with
        | some args =>
            match callRefusal? sc s args.length with
            | some why => throw s!"{why}, in the call {repr form}"
            | none => varsList sc form argsE acc
        | none => throw s!"function applications must end in NIL, but {repr form} does not"
  | .cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons body .nil))) argsE, acc =>
      let form :=
        SExpr.cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons body .nil))) argsE
      if lam.isNamed "LAMBDA" then
        match lamFormals? formalsE, argsE.toList? with
        | some formals, some args =>
            if formals.length = args.length then do
              let bodyVars ← vars sc body []
              let unused := formals.filter (fun v => !bodyVars.contains v)
              if unused.isEmpty then do
                let acc ← varsList sc form argsE acc
                pure ((bodyVars.filter (fun v => !formals.contains v)).foldl
                  (fun a v => addVar v a) acc)
              else throw (unusedMsg unused form)
            else throw s!"the lambda of {repr form} takes {argCount formals.length} and is \
                          passed {argCount args.length}"
        | none, _ => throw s!"the formals of the lambda in {repr form} are not a list of \
                              distinct legal variables"
        | some _, none => throw s!"function applications must end in NIL, but {repr form} \
                                   does not"
      else throw s!"function applications must begin with a symbol or a LAMBDA expression, \
                    but {repr form} does not"
  | .cons head rest, _ =>
      throw s!"function applications must begin with a symbol or a LAMBDA expression \
               (lambda formals body), but {repr (SExpr.cons head rest)} does not"

/-- `vars` over the arguments of the call `form`, in order. -/
def varsList (sc : Scope) (form : SExpr) :
    SExpr → List Symbol → Except String (List Symbol)
  | .nil, acc => pure acc
  | .cons a rest, acc => do
      let acc ← vars sc a acc
      varsList sc form rest acc
  | .atom _, _ => throw s!"function applications must end in NIL, but {repr form} does not"

/-- `vars` over the value forms of the bindings of the `LET` `form`. -/
def letVals (sc : Scope) (form : SExpr) :
    SExpr → List Symbol → Except String (List Symbol)
  | .nil, acc => pure acc
  | .cons (.cons _ (.cons val .nil)) rest, acc => do
      let acc ← vars sc val acc
      letVals sc form rest acc
  | .cons _ _, _ => throw s!"a binding of {repr form} is not a (variable value) pair"
  | .atom _, _ => throw s!"the bindings of {repr form} are not a list"

/-- The free variables of `(let* bindings BODY)`, given those of `BODY`:
    the binding list is read as ACL2's `let*-macro` expands it, the first
    binding outermost. Each variable must be used in what it scopes over. -/
def letStarVars (sc : Scope) (form : SExpr) :
    SExpr → List Symbol → Except String (List Symbol)
  | .nil, bodyVars => pure bodyVars
  | .cons (.cons (.atom (.symbol v)) (.cons val .nil)) rest, bodyVars => do
      let inner ← letStarVars sc form rest bodyVars
      if inner.contains v then vars sc val (inner.filter (fun u => u != v))
      else throw (unusedMsg [v] form)
  | .cons _ _, _ => throw s!"a binding of {repr form} is not a (variable value) pair"
  | .atom _, _ => throw s!"the bindings of {repr form} are not a list"

end

/-- Why `form` is not a CLOSED term a person may type, if it is not: it is
    not a term (`vars`), or it has a free variable. ACL2 (`trans-eval1`)
    refuses a form whose translation mentions a variable, before evaluating
    it, wherever the variable is: "Global variables, such as ZZ, are not
    allowed". -/
def closedRefusal? (w : World) (form : SExpr) : Option String :=
  match vars { world := w, atPrompt := true } form [] with
  | .error why => some why
  | .ok [] => none
  | .ok (v :: vs) =>
      some s!"global variables, such as {(v :: vs).reverse.map (·.name)}, are not allowed \
              (the form has free variables), in {repr form}"

/-! ## Translation: `let`, `let*` and lambda applications to closed lambdas -/

mutual

/-- ACL2's `all-vars1` (`acl2/axioms.lisp`) on a TRANSLATED term: `acc`
    with the variables of the term consed on in order of first occurrence
    (`add-to-set-eq`), so `allVars1 t []` lists them in REVERSE print order.
    A lambda application contributes its actuals only (`fargs`): a
    translated lambda is closed. The constants ACL2's translation quotes
    and this language may leave bare (`T`, a number, …) are not variables
    either way. -/
def allVars1 : SExpr → List Symbol → List Symbol
  | .atom (.symbol s), acc => if legalVariable s then addVar s acc else acc
  | .cons (.atom (.symbol q)) rest, acc =>
      if q.isNamed "QUOTE" then acc else allVars1Lst rest acc
  | .cons (.cons _ _) rest, acc => allVars1Lst rest acc
  | .cons .nil _, acc => acc
  | .cons (.atom (.number _)) _, acc => acc
  | .cons (.atom (.string _)) _, acc => acc
  | .cons (.atom (.keyword _)) _, acc => acc
  | .cons (.atom (.char _)) _, acc => acc
  | .nil, acc => acc
  | .atom (.number _), acc => acc
  | .atom (.string _), acc => acc
  | .atom (.keyword _), acc => acc
  | .atom (.char _), acc => acc

/-- `all-vars1-lst`: `allVars1` over an argument list, left to right. -/
def allVars1Lst : SExpr → List Symbol → List Symbol
  | .cons a rest, acc => allVars1Lst rest (allVars1 a acc)
  | .nil, acc => acc
  | .atom _, acc => acc

end

/-- ACL2's `make-lambda-term` (`acl2/translate.lisp`): the application
    `((LAMBDA formals body) . actuals)` made CLOSED. "body may have free
    variables that do not belong to formals, and lambdas must be closed in
    ACL2. We add the necessary extra variables to the end of formals and
    actuals": the extra variables are `(set-difference-eq (all-vars body)
    formals)`, in that order, each passed itself. -/
def mkLambdaTerm (formals : List Symbol) (actuals : List SExpr) (tbody : SExpr) : SExpr :=
  let extra := (allVars1 tbody []).filter (fun v => !formals.contains v)
  let sy (s : Symbol) : SExpr := .atom (.symbol s)
  .cons (SExpr.ofList [sy { name := "LAMBDA" }, SExpr.ofList ((formals ++ extra).map sy), tbody])
    (SExpr.ofList (actuals ++ extra.map sy))

mutual

/-- THE TRANSLATION of a form `vars` has accepted: what ACL2's translate
    (`translate11`) makes of it, for the forms of the entry language.

    * `(let ((v e) …) body)` is `((LAMBDA (v … x …) body′) e′ … x …)`
      (`translate11-let`): the values and the body translated, and the
      lambda closed by `mkLambdaTerm`. `(let () body)` still makes a lambda,
      over the body's variables;
    * `(let* (b₁ … bₙ) body)` is the translation of `(let (b₁) (let* (b₂ … bₙ)
      body))`, and `(let* () body)` that of `body` (`let*-macro`);
    * a lambda application `((lambda (v …) body) a …)` is translated as the
      `let` binding each `v` to its `a`, so an open lambda is closed too;
    * `(quote x)`, a variable and a constant are themselves; any other call
      has its arguments translated.

    It does not do the rest of what ACL2's translate does (quote a bare
    constant, expand a macro: the check has refused every macro but these,
    and the evaluator reads `1` as it reads `'1`), so on a form that uses
    only quoted constants the result is ACL2's translation exactly; that is
    what `Tests/EntryTermTest.lean` pins against the image.

    The check comes first: a shape `vars` refuses is an error here too
    (never a guess), but with no reason worth showing. -/
def translate : SExpr → Except String SExpr
  | .nil => pure .nil
  | .atom a => pure (.atom a)
  | .cons (.atom (.symbol s)) argsE =>
      let form := SExpr.cons (.atom (.symbol s)) argsE
      if s.isNamed "QUOTE" then pure form
      else if s.isNamed "LET" then
        match argsE with
        | .cons bindings (.cons body .nil) => do
            let tbody ← translate body
            let actuals ← translateVals form bindings
            let bound := boundVars bindings
            if bound.length = actuals.length then pure (mkLambdaTerm bound actuals tbody)
            else throw s!"translate: a binding of {repr form} is not a (variable value) pair"
        | _ => throw s!"translate: {repr form} is not (LET bindings body)"
      else if s.isNamed "LET*" then
        match argsE with
        | .cons bindings (.cons body .nil) => do
            let tbody ← translate body
            translateLetStar form bindings tbody
        | _ => throw s!"translate: {repr form} is not (LET* bindings body)"
      else do
        let targs ← translateList form argsE
        pure (.cons (.atom (.symbol s)) (SExpr.ofList targs))
  | .cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons body .nil))) argsE =>
      let form :=
        SExpr.cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons body .nil))) argsE
      if lam.isNamed "LAMBDA" then
        match lamFormals? formalsE with
        | some formals => do
            let tbody ← translate body
            let actuals ← translateList form argsE
            if formals.length = actuals.length then pure (mkLambdaTerm formals actuals tbody)
            else throw s!"translate: the lambda of {repr form} is not passed as many \
                          arguments as it has formals"
        | none => throw s!"translate: the formals of the lambda in {repr form} are not a \
                           list of distinct legal variables"
      else throw s!"translate: {repr form} does not begin with a symbol or a LAMBDA expression"
  | .cons head rest =>
      throw s!"translate: {repr (SExpr.cons head rest)} does not begin with a symbol or a \
               LAMBDA expression"

/-- `translate` over the arguments of the call `form`, in order. -/
def translateList (form : SExpr) : SExpr → Except String (List SExpr)
  | .nil => pure []
  | .cons a rest => do
      let ta ← translate a
      let trest ← translateList form rest
      pure (ta :: trest)
  | .atom _ => throw s!"translate: {repr form} does not end in NIL"

/-- `translate` over the value forms of the bindings of the `LET` `form`. -/
def translateVals (form : SExpr) : SExpr → Except String (List SExpr)
  | .nil => pure []
  | .cons (.cons _ (.cons val .nil)) rest => do
      let tval ← translate val
      let trest ← translateVals form rest
      pure (tval :: trest)
  | .cons _ _ => throw s!"translate: a binding of {repr form} is not a (variable value) pair"
  | .atom _ => throw s!"translate: the bindings of {repr form} are not a list"

/-- The translation of `(let* bindings BODY)`, given that of `BODY`: one
    closed lambda per binding, the first outermost (`let*-macro`). -/
def translateLetStar (form : SExpr) : SExpr → SExpr → Except String SExpr
  | .nil, tbody => pure tbody
  | .cons (.cons (.atom (.symbol v)) (.cons val .nil)) rest, tbody => do
      let inner ← translateLetStar form rest tbody
      let tval ← translate val
      pure (mkLambdaTerm [v] [tval] inner)
  | .cons _ _, _ => throw s!"translate: a binding of {repr form} is not a (variable value) pair"
  | .atom _, _ => throw s!"translate: the bindings of {repr form} are not a list"

end

/-- What an entry point makes of one form. -/
inductive Outcome
  /-- What was evaluated (the form, or the branches a top-level `if`
      chose) is a closed term, and this is its value. -/
  | value (v : SExpr)
  /-- What was evaluated is a closed term and the evaluator gave no value:
      it ran out of the fuel it was given, or it met a call the world
      cannot answer. The pass rules the second out for the form itself,
      not for the bodies already in the world: a book that redefines a
      function with another arity (BUG-039) leaves earlier callers with a
      call the evaluator refuses. -/
  | stuck
  /-- The form is not a closed term of the entry language: it is not
      evaluated. -/
  | refused (why : String)
  deriving Repr

/-- Check, translate and evaluate one CLOSED form, whole: refuse it unless
    it is a closed term (`closedRefusal?`), then `evalOpt` its translation
    (`translate`) in the empty environment. -/
def evalClosed (fuel : Nat) (w : World) (form : SExpr) : Outcome :=
  match closedRefusal? w form with
  | some why => .refused why
  | none =>
      match translate form with
      | .error why => .refused why
      | .ok term =>
          match evalOpt fuel w {} term with
          | some v => .value v
          | none => .stuck

/-- EVALUATE ONE FORM AT AN ENTRY POINT: `evalClosed`, with ACL2's lazy
    top-level `if`.

    ACL2's own exception is kept (`trans-eval0`): a TOP-LEVEL `(if c t e)`
    is not translated whole. Its test is translated and evaluated, and
    evaluation continues with the chosen branch only, recursively, "in
    order to avoid translating the unnecessary branch"; the other branch is
    never looked at, so `(if 'nil zz '2)` is 2 and `(if 't '1 (1 2 3))` is 1
    in ACL2 (observed 2026-12-12). `trans-eval0` macroexpands the form
    first, so the same holds under a top-level `(let* () body)`, which
    expands to `body`: `(let* () (if 'nil zz '2))` is 2. (`LET*` is the one
    macro of the entry language.) -/
def evalTop (fuel : Nat) (w : World) (form : SExpr) : Outcome :=
  let whole : Outcome := evalClosed fuel w form
  match form with
  | .cons (.atom (.symbol s)) (.cons a (.cons b rest)) =>
      if s.isNamed "IF" then
        match rest with
        | .cons e .nil =>
            match evalClosed fuel w a with
            | .refused why => .refused why
            | .stuck => .stuck
            | .value cv => if Logic.toBool cv then evalTop fuel w b else evalTop fuel w e
        | _ => whole
      else if s.isNamed "LET*" then
        match a, rest with
        | .nil, .nil => evalTop fuel w b
        | _, _ => whole
      else whole
  | _ => whole

/-- What an entry point makes of ONE FORM OF ITS INPUT: `evalTop`, except
    that a KEYWORD standing as a form is refused. ACL2's read-eval-print
    loop (`ld`) does not evaluate such a form: it reads it as a keyword
    COMMAND, so `:k` is an error ("Unrecognized keyword command :K") and
    `:cons 1 2` reads the next two forms as arguments and prints `(1 . 2)`
    (observed 2026-12-12). Keyword commands are not modelled (BUG-046);
    until 2026-12-12 `:k` printed `:K` here. Only the form itself is so
    read: inside it, and in the branch a top-level `if` chooses, a keyword
    is the constant (`(if 't :k '2)` is `:K` in ACL2). -/
def evalForm (fuel : Nat) (w : World) (form : SExpr) : Outcome :=
  match form with
  | .atom (.keyword k) =>
      .refused s!"the keyword :{k} stands as a form: ACL2 reads it as a keyword command, \
                  which is not modelled"
  | .nil | .atom (.symbol _) | .atom (.string _) | .atom (.number _) | .atom (.char _)
  | .cons _ _ => evalTop fuel w form

/-- The variables a `defun`'s declarations name as `IGNORE`d and as
    `IGNORABLE`, or the reason a declaration cannot be read. Each element of
    `decls` is one `(declare d …)` form; a `d` is headed by one of the
    declarations ACL2 accepts in a `defun` (`ignore`, `ignorable`,
    `irrelevant`, `type`, `xargs`, `optimize`), of which only the first two
    bear on the check. Anything else is refused, not skipped. -/
def declaredIgnores (decls : List SExpr) : Except String (List Symbol × List Symbol) :=
  decls.foldlM (init := ([], [])) fun acc decl =>
    match decl.toList? with
    | some (.atom (.symbol d) :: ds) =>
        if d.isNamed "DECLARE" then
          ds.foldlM (init := acc) fun (ign, ignb) dcl =>
            match dcl.toList? with
            | some (.atom (.symbol k) :: names) =>
                let syms : Except String (List Symbol) := names.mapM fun
                  | .atom (.symbol v) => pure v
                  | other => throw s!"{repr other} is not a symbol, in the declaration {repr dcl}"
                if k.isNamed "IGNORE" then do pure (ign ++ (← syms), ignb)
                else if k.isNamed "IGNORABLE" then do pure (ign, ignb ++ (← syms))
                else if k.isNamed "IRRELEVANT" || k.isNamed "TYPE" || k.isNamed "XARGS"
                    || k.isNamed "OPTIMIZE" then pure (ign, ignb)
                else throw s!"the declaration {repr dcl} is not one a defun may have"
            | _ => throw s!"the declaration {repr dcl} is not a list headed by a symbol"
        else throw s!"{repr decl} is not a DECLARE form"
    | _ => throw s!"{repr decl} is not a DECLARE form"

/-- Why the BODY of `(defun name formals decls… body)` must be refused, if
    it must (`chk-free-and-ignored-vars`, `acl2/history-management.lisp`,
    after translation; each case observed 2026-12-12):

    * a formal names a stobj (`Scope.stobj`; "The variable symbol STATE
      should not be used as a formal parameter …");
    * the body is not a term in the scope `sc` (`vars`, in full: a `defun`
      has no lazy top-level `if`);
    * the body has a free variable that is not a formal ("The body of F4
      contains a free occurrence of the variable symbol Y");
    * a declaration names as `IGNORE`d or `IGNORABLE` something that is not
      a formal ("The variables of an IGNORE declaration must be introduced
      in the immediately superior lexical environment");
    * a formal is declared `IGNORE`d and used;
    * a formal is not used and not declared `IGNORE`d or `IGNORABLE` ("The
      formal variable Y is not used in the definition of F5 …").

    The guard and measure terms of an `xargs` declaration are not read
    (BUG-045). -/
def defunBodyRefusal? (sc : Scope) (formals : List Symbol) (decls : List SExpr)
    (body : SExpr) : Option String :=
  let names (vs : List Symbol) : List String := vs.map (·.name)
  let check : Except String Unit := do
    let stobjs := formals.filter sc.stobj
    unless stobjs.isEmpty do
      throw s!"the formal {names stobjs} names a single-threaded object (stobjs are not \
               modelled)"
    let bodyVars ← (vars sc body []).mapError (s!"the body is not a term: {·}")
    let free := bodyVars.filter (fun v => !formals.contains v)
    unless free.isEmpty do
      throw s!"the body contains a free occurrence of {names free.reverse}"
    let (ign, ignb) ← declaredIgnores decls
    let strangers := (ign ++ ignb).filter (fun v => !formals.contains v)
    unless strangers.isEmpty do
      throw s!"{names strangers} is declared IGNOREd or IGNORABLE and is not a formal"
    let usedIgnored := ign.filter (fun v => bodyVars.contains v)
    unless usedIgnored.isEmpty do
      throw s!"{names usedIgnored} is declared IGNOREd and used in the body"
    let unused := formals.filter (fun v =>
      !bodyVars.contains v && !ign.contains v && !ignb.contains v)
    unless unused.isEmpty do
      throw s!"the formal {names unused} is not used in the body and is not declared \
               IGNOREd or IGNORABLE"
  match check with
  | .ok () => none
  | .error why => some why

end EntryTerm

namespace World

/-- Why `(defun name formals …)` must not be installed, if it must not: the
    name (`defunNameRefusal?`, for an ACL2-package name; a like-named symbol
    of another package is an ordinary function name, BUG-017) or the formals
    (`formalsRefusal?`). A `.lisp` book has no ground-zero snapshots. -/
def defunRefusal? (name : Symbol) (formals : List Symbol) : Option String :=
  match (if name.package = "ACL2" then defunNameRefusal? name.name false else none) with
  | some why => some why
  | none => formalsRefusal? formals

/-- The `(name, number of formals)` of each member of a `mutual-recursion`,
    which ACL2 requires to be `defun`s. -/
def cliqueOf (events : List Event) : Except String (List (Symbol × Nat)) :=
  events.mapM fun
    | .defun name formals _ _ _ => pure (name, formals.length)
    | .inPackage _ | .includeBook _ _ | .defthm _ _ | .defmacro _ _ _ _ _
    | .mutualRecursion _ | .local _ | .inTheory _ | .encapsulate _ | .makeEvent _
    | .defrec _ _ | .defconst _ _ | .defstobj _ _ | .table _ _ | .skip _ =>
        throw "mutual-recursion: every member must be a defun"

/-- Install an event, ignoring proof obligations. `clique` is the functions
    of the `mutual-recursion` the event is a member of (empty otherwise).

    FAILS on a `defun` that `defunRefusal?` refuses (owner ruling
    2026-12-11): until then a book's `(defun car (x) '42)` replaced the
    builtin for every later form, a `(defun if …)` was installed and never
    called, and formals ACL2 rejects (`(t)`, `(x x)`, `(*c*)`, `(&rest)`)
    were bound.

    FAILS on a `defun` whose BODY is not a term over its formals (owner
    ruling 2026-12-12; `EntryTerm.defunBodyRefusal?`), as ACL2 rejects it:
    until then the body was installed unread, and `(defun f (x) (cons x y))`
    or a body with `pi` in a branch had a value wherever evaluation did not
    reach the fault. The body may call the function itself and the other
    members of its `mutual-recursion`, and functions the world already
    holds; a forward reference is refused, as in ACL2. What is installed is
    the body's TRANSLATION (`EntryTerm.translate`; 2026-12-12), as in ACL2,
    whose stored body has a closed lambda application for each `let`: the
    evaluator has no `LET`. (The world is not
    always ACL2's: `local` and `encapsulate` are flattened here, so a
    definition ACL2 would have dropped at the end of its scope is still
    there to be called, BUG-048, and a name ACL2 itself defines is not
    known unless it is an evaluator builtin, BUG-047.)

    FAILS on a `defconst` too (2026-12-12): the evaluator has no constants,
    and refuses a `*c*` name wherever one is read, so a world that recorded
    the event could not honour it. Until then the event was stored in
    `consts`, which nothing reads, and a later `*c*` evaluated as an unbound
    variable, to `nil`. (A proof log's world is built by
    `Development.toWorld`, not here; ACL2 has replaced each constant by its
    value in the terms it logs.) -/
partial def stepIn (clique : List (Symbol × Nat)) (w : World) (event : Event) :
    Except String World :=
  match event with
  | .inPackage name => pure { w with package := { w.package with current := name } }
  | .includeBook _ _ => pure w
  | .defun name formals _ decls body =>
      match defunRefusal? name formals with
      | some why => throw s!"defun {name.name}: {why}"
      | none =>
          let defining := if clique.isEmpty then [(name, formals.length)] else clique
          match EntryTerm.defunBodyRefusal? { world := w, defining } formals decls body with
          | some why => throw s!"defun {name.name}: {why}"
          | none =>
              match EntryTerm.translate body with
              | .error why => throw s!"defun {name.name}: {why}"
              | .ok tbody => pure { w with defs := w.defs.insert name (formals, tbody) }
  | .defthm name info => pure { w with theorems := w.theorems.insert name info }
  | .defmacro name formals _ _ body =>
      pure { w with macros := w.macros.insert name (formals, body) }
  | .local e => stepIn [] w e
  | .inTheory expr => pure { w with theories := w.theories ++ [TheoryExpr.ofSExpr expr] }
  | .mutualRecursion evs => do
      let clique ← cliqueOf evs
      evs.foldlM (stepIn clique) w
  | .encapsulate evs => evs.foldlM (stepIn []) w
  | .makeEvent body =>
      match Event.generatedEvents body with
      | [] => pure w
      | generated => generated.foldlM (stepIn []) w
  | .defrec name fields => pure { w with recs := w.recs.insert name fields }
  | .defconst name _ =>
      throw s!"defconst {name.name}: constants are not modelled (the evaluator gives a \
               name with the syntax of a constant no value)"
  | .defstobj name fields => pure { w with stobjs := w.stobjs.insert name fields }
  | .table name args => pure { w with tables := w.tables.insert name args }
  | .skip _ => pure w

/-- Install a top-level event (`stepIn` outside any `mutual-recursion`). -/
def step (w : World) (event : Event) : Except String World :=
  stepIn [] w event

/-- Replay a script of events starting from an empty world; fails at the
    first event `step` refuses. -/
def replay (events : List Event) : Except String World :=
  events.foldlM step empty

/-- Replay events extending an existing world; fails at the first event
    `step` refuses. -/
def extend (w : World) (events : List Event) : Except String World :=
  events.foldlM step w

end World

end ACL2
