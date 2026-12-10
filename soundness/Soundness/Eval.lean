import Soundness.Interp

/-!
# Evaluating Kestrel terms in our structure

Simp infrastructure (`ksimp`) that turns "`axiomX` is valid in `ourStruct`"
into a statement about the `Logic` primitives, plus the assumption the whole
development makes about how the unmodelled symbol layer denotes four symbols
(`SymLayer`).
-/

namespace ACL2.Soundness

open ACL2.Logic

attribute [ksimp] evalTerm_call evalTerm_var evalTerm_const List.map_cons List.map_nil
  holds_eq holds_not holds_or holds_neq holds_imp
attribute [ksimp] constZero constOne constNil constString varName varC varL varN varP varQ varR varX varY varZ varX1 varX2 varY1 varY2 varLst varPkg varPkgName varStr callAcl2Count callAcl2Numberp callAtom callBadAtom callBadAtomLeq callBinaryPlus callBinaryTimes callBooleanp callCar callCdr callCharacterListp callCharacterp callCharCode callCodeChar callCoerce callComplex callComplexRationalp callCons callConsp callDenominator callEqual callFix callIf callIff callImagpart callImplies callIntegerAbs callIntegerp callInternInPackageOfSymbol callLen callLength callLessThan callMakeCharacterList callMemberEqual callMemberSymbolName callNatp callNoDuplicatespEqual callNot callNumerator callOFinp callOFirstCoeff callOFirstExpt callOLessThan callOP callORst callPkgImports callPkgWitness callPosp callRationalp callRealpart callStringp callSymbolListp callSymbolName callSymbolp callSymbolPackageName callUnaryMinus callUnarySlash Term.add Term.mul Term.neg Term.sub Term.inv Term.div Term.and Term.or Term.leq Term.geq Term.caar Term.cdar

variable (sym : SymPrims) (ρ : Valuation SExpr)

@[ksimp] theorem evalTerm_nat : ∀ n : Nat,
    evalTerm (ourStruct sym) ρ (Term.nat n) = intVal n
  | 0 => by simp [Term.nat, ksimp]
  | 1 => by simp [Term.nat, ksimp]
  | n + 2 => by
    have ih := evalTerm_nat (n + 1)
    simp only [Term.nat, Term.add, ksimp, ih, intVal, Logic.plus_int]
    congr 3
    omega

@[ksimp] theorem evalTerm_int_neg (n : Nat) :
    evalTerm (ourStruct sym) ρ (callUnaryMinus (Term.nat n)) = intVal (-(n : Int)) := by
  simp [ksimp, Logic.neg, Logic.toRat, Logic.mkNumber]

/-- A quoted character evaluates to that character. -/
@[ksimp] theorem evalTerm_char (c : UInt8) :
    evalTerm (ourStruct sym) ρ (Term.char c) = .atom (.char c) := by
  have h : (c.toNat : Int) < 256 := by have := c.toNat_lt; omega
  simp [Term.char, ksimp, Logic.codeChar, h]

@[ksimp] theorem evalTerm_list : ∀ ts : List KTerm,
    evalTerm (ourStruct sym) ρ (Term.list ts) =
      SExpr.ofList (ts.map (evalTerm (ourStruct sym) ρ))
  | [] => by simp [Term.list, ksimp, SExpr.ofList]
  | t :: ts => by simp [Term.list, ksimp, SExpr.ofList, evalTerm_list ts]

theorem makeCharacterList_chars : ∀ cs : List UInt8,
    Logic.makeCharacterList (SExpr.ofList (cs.map fun c => SExpr.atom (.char c))) = cs
  | [] => by simp [SExpr.ofList, Logic.makeCharacterList]
  | c :: cs => by simp [SExpr.ofList, Logic.makeCharacterList, makeCharacterList_chars cs]

/-- A quoted string evaluates to the Lean string with those code points. -/
theorem evalTerm_string (codes : List UInt8) :
    evalTerm (ourStruct sym) ρ (Term.string codes) =
      strVal (String.ofList (codes.map fun c => Char.ofNat c.toNat)) := by
  have hne : (symStringVal == symListVal) = false := by decide
  simp only [Term.string, ksimp, List.map_map, Logic.coerce, hne]
  have : (List.map (evalTerm (ourStruct sym) ρ ∘ Term.char) codes) =
      codes.map fun c => SExpr.atom (.char c) := by
    apply List.map_congr_left; intro c _; simp [ksimp]
  rw [this, makeCharacterList_chars]
  simp

/-- The assumption every result here makes about the symbol layer our model
    does not have (`INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`): the four
    symbols the Kestrel axioms spell out as terms (`T`, `NIL`, `LIST`,
    `STRING`) denote the values our model uses for them. Satisfiable
    (`symWitness`, `Soundness/Target.lean`). -/
class SymLayer (sym : SymPrims) : Prop where
  t : ∀ ρ, evalTerm (ourStruct sym) ρ symT = SExpr.t
  nil : ∀ ρ, evalTerm (ourStruct sym) ρ symNil = SExpr.nil
  list : ∀ ρ, evalTerm (ourStruct sym) ρ symList = symListVal
  string : ∀ ρ, evalTerm (ourStruct sym) ρ symString = symStringVal

attribute [ksimp] SymLayer.t SymLayer.nil SymLayer.list SymLayer.string

end ACL2.Soundness
