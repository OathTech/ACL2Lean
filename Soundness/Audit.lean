import Soundness.Target
import Soundness.SymTarget
import Soundness.WorldTarget
import Soundness.RevBook
import Soundness.BetaBook

/-!
# Axiom audit

`#print axioms` for the headline theorems, the findings, and every per-axiom
obligation. Expected for every line: `propext`, `Classical.choice`,
`Quot.sound` only (some lines show a subset). Read the output in the build
log; this file is a report, not a gate.

State reported (2026-12-11): 11 rules, 33 formula axioms and 87 term axioms
of the Kestrel logic, all proved valid — 67 term axioms for every
interpretation `sym` with `SymLayer` and `BadAtomLeqInterp`, the 20
symbol/package axioms for the exhibited interpretation `symFull`. No axiom
is refuted and none is assumed. One agreement statement
(`MEMBER-SYMBOL-NAME`) is false. World functions: the model theorems hold in
`worldStruct w symFull` under `WorldOK w` and totality, and are instantiated
on the book `02-rev` (last two blocks).
-/

open ACL2.Soundness

-- THE HEADLINE (`Soundness/SymTarget.lean`): soundness and non-refutation
-- for the full Kestrel logic (`Provable`), no hypothesis
#print axioms soundness_symFull
#print axioms soundness_exists
#print axioms full_holds_not_refutable
#print axioms full_valid_not_refutable
#print axioms provable_consistent
#print axioms provable_evalOpt
#print axioms provable_evalOpt_defs
#print axioms provable_evalOpt_kestrelWorld

-- for every interpretation meeting stated assumptions (`Soundness/Target.lean`)
#print axioms soundness_full
#print axioms full_provable_evalOpt
#print axioms full_provable_evalOpt_defs
#print axioms soundness_fragment
#print axioms holds_not_refutable
#print axioms valid_not_refutable
#print axioms soundness_fragment_exists
#print axioms fragment_provable_evalOpt
#print axioms fragment_provable_evalOpt_defs
#print axioms fragment_provable_evalOpt_kestrelWorld

-- where soundness fails: `'LIST` not denoting the model's `LIST`
-- (was `full_soundness_false`, for every `sym`: no longer true)
#print axioms soundness_fails_without_list

-- their main ingredients
#print axioms soundness_from
#print axioms soundness_of_models
#print axioms provableFrom_of_provable
#print axioms ourPropCore
#print axioms ordLt_wf
#print axioms bridge
#print axioms bridge_defs
#print axioms evT_sound
#print axioms agree_schema
#print axioms defined_agree
#print axioms formulaAxioms_valid
#print axioms provedTermAxioms_valid
#print axioms symPkgTermAxioms_valid
#print axioms termAxioms_valid

-- the 15 agreement theorems: `evalOpt` on ACL2's definition converges to
-- the `Ext` value (value form `agree_*`, call form `evalOpt_*`)
#print axioms agree_ACL2_COUNT
#print axioms agree_BAD_ATOM
#print axioms agree_CHARACTER_LISTP
#print axioms agree_INTEGER_ABS
#print axioms agree_LENGTH
#print axioms agree_MAKE_CHARACTER_LIST
#print axioms agree_MEMBER_EQUAL
#print axioms agree_NO_DUPLICATESP_EQUAL
#print axioms agree_O_FINP
#print axioms agree_O_FIRST_COEFF
#print axioms agree_O_FIRST_EXPT
#print axioms agree_OLt
#print axioms agree_O_P
#print axioms agree_O_RST
#print axioms agree_SYMBOL_LISTP
#print axioms evalOpt_ACL2_COUNT
#print axioms evalOpt_BAD_ATOM
#print axioms evalOpt_CHARACTER_LISTP
#print axioms evalOpt_INTEGER_ABS
#print axioms evalOpt_LENGTH
#print axioms evalOpt_MAKE_CHARACTER_LIST
#print axioms evalOpt_MEMBER_EQUAL
#print axioms evalOpt_NO_DUPLICATESP_EQUAL
#print axioms evalOpt_O_FINP
#print axioms evalOpt_O_FIRST_COEFF
#print axioms evalOpt_O_FIRST_EXPT
#print axioms evalOpt_OLt
#print axioms evalOpt_O_P
#print axioms evalOpt_O_RST
#print axioms evalOpt_SYMBOL_LISTP

-- the 16th: `MEMBER-SYMBOL-NAME` (agreement false on a cons; true on a non-cons)
#print axioms memberSymbolName_diverges
#print axioms memberSymbolName_diverges_kestrelWorld
#print axioms memberSymbolName_atom

-- refuted axioms: none (`not_ax_SquareOfI`, `not_ax_ImagpartComplex` and
-- `not_ax_CoerceInverse2` are gone; `ax_SquareOfI`, `ax_ImagpartComplex` and
-- `ax_CoerceInverse2` are among the obligations below)

-- evidence on the symbol/package layer
#print axioms symbol_unique
#print axioms two_spellings_not_one_symbol
#print axioms acl2_CAR_and_commonLisp_CAR
#print axioms list_symbol_forced
#print axioms literal_reading_refuted
#print axioms commonLisp_LIST_relabelled
#print axioms symPkgAxioms_force

-- the 100 axiom obligations proved for every `sym` (33 formula axioms, 67
-- term axioms; `ax_BooleanpBadAtomLeq` under `BadAtomLeqInterp`)
#print axioms ax_EqualityForEqual
#print axioms ax_Reflexivity
#print axioms ax_TIsNotNil
#print axioms ax_EqualDefT
#print axioms ax_EqualDefNil
#print axioms ax_IfDefNil
#print axioms ax_IfDefNotNil
#print axioms ax_NotDef
#print axioms ax_ImpliesDef
#print axioms ax_IffDef
#print axioms ax_BooleanpDef
#print axioms ax_Acl2NumberpDef
#print axioms ax_FixDef
#print axioms ax_CharacterListpDef
#print axioms ax_MemberSymbolNameDef
#print axioms ax_AtomDef
#print axioms ax_MakeCharacterListDef
#print axioms ax_NatpDef
#print axioms ax_PospDef
#print axioms ax_OFinpDef
#print axioms ax_OFirstExptDef
#print axioms ax_OFirstCoeffDef
#print axioms ax_ORstDef
#print axioms ax_OLessThanDef
#print axioms ax_OPDef
#print axioms ax_LenDef
#print axioms ax_LengthDef
#print axioms ax_IntegerAbsDef
#print axioms ax_Acl2CountDef
#print axioms ax_SymbolListpDef
#print axioms ax_MemberEqualDef
#print axioms ax_NoDuplicatespEqualDef
#print axioms ax_BadAtomDef
#print axioms ax_BooleanValuedFunctions
#print axioms ax_DisjointComplexRationalpAndRationalp
#print axioms ax_IntegerImpliesRational
#print axioms ax_Disjointness
#print axioms ax_Closure
#print axioms ax_AssociativityOfPlus
#print axioms ax_CommutativityOfPlus
#print axioms ax_UnicityOf0
#print axioms ax_InverseOfPlus
#print axioms ax_AssociativityOfTimes
#print axioms ax_CommutativityOfTimes
#print axioms ax_UnicityOf1
#print axioms ax_InverseOfTimes
#print axioms ax_Distributivity
#print axioms ax_LessThanOnOthers
#print axioms ax_Zero
#print axioms ax_Trichotomy
#print axioms ax_Positive
#print axioms ax_RationalImplies1
#print axioms ax_RationalImplies2
#print axioms ax_ComplexImplies1
#print axioms ax_NonzeroImagpart
#print axioms ax_NonnegativeProduct
#print axioms ax_Integer0
#print axioms ax_Integer1
#print axioms ax_0LessThan1
#print axioms ax_IntegerStep
#print axioms ax_LowestTerms
#print axioms ax_ConspCons
#print axioms ax_CarCdrElim
#print axioms ax_CarCons
#print axioms ax_CdrCons
#print axioms ax_CharCodeType
#print axioms ax_CodeCharType
#print axioms ax_CodeCharCharCodeIsIdentity
#print axioms ax_CharCodeCodeCharIsIdentity
#print axioms ax_CoerceInverse1
#print axioms ax_CoerceInverse2
#print axioms ax_StringpCoerce
#print axioms ax_CharacterListpCoerce
#print axioms ax_NilSymbol
#print axioms ax_StringSymbol
#print axioms ax_CompletionOfPlus
#print axioms ax_CompletionOfTimes
#print axioms ax_CompletionOfUnaryMinus
#print axioms ax_CompletionOfUnarySlash
#print axioms ax_CompletionOfLessThan
#print axioms ax_CompletionOfCar
#print axioms ax_CompletionOfCdr
#print axioms ax_CompletionOfCharCode
#print axioms ax_CompletionOfCodeChar
#print axioms ax_CompletionOfCoerce
#print axioms ax_CompletionOfDenominator
#print axioms ax_CompletionOfImagpart
#print axioms ax_CompletionOfNumerator
#print axioms ax_CompletionOfRealpart
#print axioms ax_Acl2CountType
#print axioms ax_BadAtomLeqAntisymmetric
#print axioms ax_BadAtomLeqTransitive
#print axioms ax_BadAtomLeqTotal
#print axioms ax_BooleanpBadAtomLeq
#print axioms ax_ComplexDefinition
#print axioms ax_SquareOfI
#print axioms ax_ImagpartComplex
#print axioms ax_RealpartImagpartElim
#print axioms ax_RealpartComplex
#print axioms ax_CompletionOfComplex

-- the 20 symbol/package term axioms, proved for the reading of
-- `Soundness/SymInterp.lean` (19 for every import list with `ImportOK`,
-- `ACL2-PACKAGE` for the Kestrel list); `symPkgAxioms_interp` assembles them
#print axioms SymInterp.ax_SymbolPackageNamePkgWitnessName
#print axioms SymInterp.ax_SymbolNamePkgWitness
#print axioms SymInterp.ax_StringpSymbolNameAndPackageName
#print axioms SymInterp.ax_SymbolpInternInPackageOfSymbol
#print axioms SymInterp.ax_InternInPackageOfSymbolSymbolName
#print axioms SymInterp.ax_SymbolNameInternInPackageOfSymbol
#print axioms SymInterp.ax_LispPackage
#print axioms SymInterp.ax_KeywordPackage
#print axioms ax_Acl2Package
#print axioms SymInterp.ax_Acl2InputChannelPackage
#print axioms SymInterp.ax_Acl2OutputChannelPackage
#print axioms SymInterp.ax_SymbolPackageNameInternInPackageOfSymbol
#print axioms SymInterp.ax_InternInPackageOfSymbolIsIdentity
#print axioms SymInterp.ax_CompletionOfInternInPackageOfSymbol
#print axioms SymInterp.ax_CompletionOfSymbolName
#print axioms SymInterp.ax_CompletionOfSymbolPackageName
#print axioms SymInterp.ax_CompletionOfPkgImports
#print axioms SymInterp.ax_SymbolListpPkgImports
#print axioms SymInterp.ax_NoDuplicatespEqPkgImports
#print axioms SymInterp.ax_SymbolpPkgWitness

-- the exhibited interpretation `symFull` meets all three assumptions
#print axioms kestrelImportOK
#print axioms symPkgAxioms_interp
#print axioms symLayer_interp
#print axioms badAtomLeq_interp
#print axioms symPkg_satisfiable

-- conservativity, and what quoted symbol constants denote
#print axioms holds_interp_symFree
#print axioms symFree_not_refutable
#print axioms symFree_subst_not_refutable
#print axioms SymInterp.mk_spec
#print axioms SymInterp.mk_label
#print axioms SymInterp.labelPkg_natural
#print axioms SymInterp.nameStr_nameBytes
#print axioms SymInterp.nameBytes_nameStr
#print axioms SymInterp.nameStr_ascii
#print axioms SymInterp.nameBytes_ascii
#print axioms symbol_const_reader
#print axioms symbol_const_reader_ascii
#print axioms symbol_const_reader_upcased
#print axioms symbol_const_acl2
#print axioms symbol_const_cl_imported
#print axioms symFull_symbol_const
#print axioms nil_package_forced
#print axioms no_empty_package

-- WORLD FUNCTIONS (`Soundness/WorldStruct.lean`, `WorldCompat.lean`,
-- `WorldBridge.lean`, `Translate.lean`, `WorldTotal.lean`, `WorldTarget.lean`):
-- soundness, non-refutation and the evaluator form with book-defined functions
#print axioms soundness_world
#print axioms soundness_world_defAxioms
#print axioms soundness_world_interp
#print axioms soundness_world_of
#print axioms world_holds_not_refutable
#print axioms world_defAxioms_not_refutable
#print axioms provable_evalOpt_world
#print axioms provable_evalOpt_translate
#print axioms valid_of_evTrue
#print axioms replayed_not_refutable
#print axioms defAxiom_valid
#print axioms worldStruct_fn
#print axioms worldSym_interp
#print axioms WorldOK.of_check
#print axioms agree_of_compat
#print axioms callBuiltin_mem
#print axioms memberSymbolName_not_total
#print axioms worldOK_empty
#print axioms worldOK_kestrelWorld
#print axioms bridge_world
#print axioms translate_denotes
#print axioms defAxioms_isDefAxiom
#print axioms total_of_quoted
#print axioms EvaluableDefs.toIn

-- THE INSTANCE (`Soundness/RevBook.lean`): the book `02-rev`, world
-- `revWorldD`, replayed statement `app-assoc`
#print axioms RevBook.app_assoc_not_refutable
#print axioms RevBook.appAssoc_valid
#print axioms RevBook.rev_soundness
#print axioms RevBook.rev_consistent
#print axioms RevBook.revWorld_ok
#print axioms RevBook.revWorld_total
#print axioms RevBook.revTot_all
#print axioms RevBook.revAxioms_card
#print axioms RevBook.appAxiom_mem
#print axioms RevBook.revAxiom_mem
#print axioms RevBook.appAssoc_translate

-- a logged body with a lambda (`Soundness/BetaBook.lean`): book
-- `p2-beta-preprocess`, world `betaWorldD`
#print axioms BetaBook.g_axiom
#print axioms BetaBook.g_body
#print axioms BetaBook.betaWorld_total
#print axioms BetaBook.beta_soundness
#print axioms ksym_spot
