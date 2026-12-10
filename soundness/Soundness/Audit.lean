import Soundness.Target

/-!
# Axiom audit

`#print axioms` for the headline theorems, the findings, and every per-axiom
obligation. Expected for every line: `propext`, `Classical.choice`,
`Quot.sound` only (some lines show a subset). Read the output in the build
log; this file is a report, not a gate.
-/

open ACL2.Soundness

-- headline theorems
#print axioms soundness_fragment
#print axioms soundness_fragment_exists
#print axioms soundness_core
#print axioms fragment_provable_evalOpt
#print axioms core_provable_evalOpt
#print axioms full_soundness_false

-- their main ingredients
#print axioms soundness_from
#print axioms soundness_of_models
#print axioms provableFrom_of_provable
#print axioms ourPropCore
#print axioms ordLt_wf
#print axioms bridge
#print axioms formulaAxioms_valid
#print axioms provedTermAxioms_valid
#print axioms symPkgTermAxioms_valid
#print axioms coreTermAxioms_valid

-- refuted axioms
#print axioms not_ax_SquareOfI
#print axioms not_ax_ImagpartComplex
#print axioms not_ax_CoerceInverse2

-- evidence on the symbol/package layer
#print axioms symbol_unique
#print axioms two_spellings_not_one_symbol
#print axioms acl2_CAR_and_commonLisp_CAR
#print axioms list_symbol_forced
#print axioms literal_reading_refuted
#print axioms commonLisp_LIST_relabelled
#print axioms symPkgAxioms_force

-- the 97 axiom obligations proved (33 formula axioms, 64 term axioms)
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
#print axioms ax_RealpartImagpartElim
#print axioms ax_RealpartComplex
#print axioms ax_CompletionOfComplex
