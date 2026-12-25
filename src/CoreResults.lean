/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AlbertExceptionality
public import AlternativeCliffordVolume
public import Bridge.PrintedCriterion
public import Bridge.UniverseHorizon
public import Bridge.VersionThreeWordBounds
public import ComplexDyadPairing
public import FiniteHistoryNullity
public import LengthSeven.PrescribedShortHistories
public import MatchingModels.UniversalSix
public import OctonionicWalkGram
public import TetrahedronHilbert
public import ThreeAtomAndFourPoint

/-! # Named results for sequential ideal measurements

The aliases give descriptive entry points to the core results. Their types are inherited
from the corresponding theorems. The numbered coverage table also lists supporting lemmas
and gives the relation between the mathematical statement and the Lean declaration.
-/

@[expose] public section

namespace AlbertSequential.CoreResults

/-- The criterion for a finite family of atoms to admit a sequential projective representation. -/
alias albertCriterion := AlbertChallenge.Bridge.printed_albert_criterion

/-- Three atoms lie in a common complex Jordan subalgebra, with a qutrit simulation. -/
alias threeAtomsInComplexWindow := AlbertSequential.complexTripleContract_holds

/-- The sign and zero set of the four-point invariant on atom quadruples. -/
alias fourPointCriterion := AlbertSequential.thm_fourpoint

/-- The tetrahedron statistic vanishes for real Hilbert-space idempotents satisfying the ordered
corner relations, with positive off-diagonal overlaps and a nonzero base. -/
alias tetrahedronIdentity := AlbertSequential.hilbert_tetrahedronNormalized_eq_zero

/-- For symmetric functions standing for the overlaps and shape invariants, with positive
off-diagonal overlaps, the tetrahedron statistic times the product of the six overlaps gives the
four-point invariant. -/
alias tetrahedronTraceIdentity := AlbertSequential.prop_Dacal_poly

/-- For symmetric functions standing for the overlaps and shape invariants, with positive
off-diagonal overlaps, the tetrahedron statistic is independent of the base and order. -/
alias tetrahedronOrderIndependence := AlbertSequential.fpTetraDtet_perm_invariant

/-- Jordan homomorphisms from the Albert algebra into associative real algebras vanish. -/
alias albertJordanHomZero := AlbertSequential.albertJordanHom_eq_zero

/-- A two-block quaternionic mixture realizes every generating quadruple through six presses from the maximally mixed state. -/
alias sixStepQuaternionicMixture := AlbertSequential.MatchingModels.prop_cer_universalsix_witness

/-- For every generating quadruple, from the maximally mixed state, seven is the minimum separating
word length. -/
alias minimumSeparatingWordLength := AlbertChallenge.Bridge.least_separating_length_all_universes

/-- For each generating quadruple, from the maximally mixed state, words through seven presses
beginning with yes on test 0 give one positive margin for all sequential projective
representations. -/
alias positiveSevenStepMargin := AlbertChallenge.Bridge.positive_seven_step_margin_bridge

/-- For each generating quadruple and every Albert state, the words through seven presses beginning with yes suffice for
exclusion. The first test may vary across the words. -/
alias sevenStepsEveryState := AlbertChallenge.Bridge.seven_steps_every_state_bridge

/-- The normalized atoms generate the standard complex Jordan subalgebra. -/
alias normalizedThreeAtomGeneration := AlbertSequential.lemma_A_generate_three

/-- The comparison form satisfies the required short-history relations. -/
alias octonionicComparisonForm := AlbertSequential.OctonionicWalkComparison.native_tablemodel

/-- The word constraints determine the Gram matrix in the octonionic comparison. -/
alias octonionicComparisonGram := AlbertSequential.OctonionicWalkComparison.native_gram28

/-- The short-history span contains three vectors with the stated negative determinant. -/
alias octonionicNegativeGram := AlbertSequential.OctonionicWalkComparison.native_negative

end AlbertSequential.CoreResults
