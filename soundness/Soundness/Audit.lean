import Soundness.Target

/-!
# Axiom audit

`#print axioms` for every declaration this workspace claims as proved, and
for the skeleton theorems that still rest on `sorry` (expected to show
`sorryAx`). Read the output in the build log; nothing here is a gate.
-/

open ACL2.Soundness

-- model-independent results (expected: propext, Classical.choice, Quot.sound)
#print axioms soundness_from
#print axioms soundness_of_models
#print axioms provableFrom_of_provable
#print axioms ourPropCore

-- findings (expected: standard axioms only)
#print axioms full_soundness_false
#print axioms not_ax_SquareOfI
#print axioms not_ax_ImagpartComplex
#print axioms not_ax_CoerceInverse2

-- the 66 axiom obligations claimed proved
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
#print axioms ax_CommutativityOfPlus
#print axioms ax_UnicityOf0
#print axioms ax_CommutativityOfTimes
#print axioms ax_UnicityOf1
#print axioms ax_Zero
#print axioms ax_RationalImplies1
#print axioms ax_ComplexImplies1
#print axioms ax_NonzeroImagpart
#print axioms ax_Integer0
#print axioms ax_Integer1
#print axioms ax_0LessThan1
#print axioms ax_IntegerStep
#print axioms ax_ConspCons
#print axioms ax_CarCdrElim
#print axioms ax_CarCons
#print axioms ax_CdrCons
#print axioms ax_CharCodeType
#print axioms ax_CodeCharType
#print axioms ax_CodeCharCharCodeIsIdentity
#print axioms ax_StringpCoerce
#print axioms ax_NilSymbol
#print axioms ax_StringSymbol
#print axioms ax_CompletionOfUnaryMinus
#print axioms ax_CompletionOfCar
#print axioms ax_CompletionOfCdr
#print axioms ax_CompletionOfCharCode
#print axioms ax_CompletionOfDenominator
#print axioms ax_CompletionOfImagpart
#print axioms ax_CompletionOfNumerator
#print axioms ax_CompletionOfRealpart

-- skeleton: expected to show sorryAx
#print axioms formulaAxioms_valid
#print axioms coreTermAxioms_valid
#print axioms ordLt_wf
#print axioms exists_primAxioms
#print axioms soundness_core_of
#print axioms soundness_core
#print axioms bridge
