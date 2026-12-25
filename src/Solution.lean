/- Apache-2.0. Proofs of the statements of `Challenge`, which accompanies the paper "On sequential
ideal measurements in the exceptional Jordan algebra". The statements match Challenge.lean. -/
module

public import ChallengeDefs
public import Bridge.AlbertHeadlines
public import Bridge.Exclusion
public import Bridge.C12
public import Bridge.Seven
public import Bridge.Least
public import Bridge.Matrix
public import Bridge.Criterion
public import Bridge.Atoms
public import Bridge.VersionThreeWordBounds
public import TetrahedronHilbert
public import CoreResults
public import AlbertExceptionality

/-!
# Solution: proofs of the statements of `Challenge`

The definitions are those of `ChallengeDefs` (the Challenge's definition prefix, verbatim). The proofs use the bridge layer and the development's tetrahedron and exceptionality theorems.
-/

@[expose] public section
noncomputable section

namespace AlbertChallenge

universe u v

/-! ## Theorems -/

/-- **No representation for generating atoms** (Theorem 3.1 and Corollary 4.11).
If atoms generate `J`, no representation reproduces all their word probabilities from any
`ρ`. -/
theorem no_representation_of_generates {n : ℕ} (p : Fin n → Albert) (hp : ∀ i, IsAtom (p i))
    (hg : Generates p) (ρ : Albert) : NoRepresentationOn.{v} p ρ Set.univ := by
  exact Bridge.no_representation_bridge p hp hg ρ

/-- **Seven steps suffice for every generating quadruple** (Theorem 5.1(a)). From `e/3` no
representation reproduces every word of length at most seven beginning with "yes" on test `0`;
from `p_0` none reproduces every word of length at most six. -/
theorem seven_steps_exclude (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i)) (hg : Generates p) :
    NoRepresentationOn.{v} p maximallyMixed (yesFirstUpTo 7) ∧
      NoRepresentationOn.{v} p (p 0) (wordsUpTo 4 6) := by
  exact Bridge.seven_steps_bridge p hp hg

/-- **Six steps never suffice** (Proposition 5.2): for every generating quadruple a
representation on `ℂ¹²` reproduces every word of length at most six from `e/3`. -/
theorem six_step_model (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i)) (hg : Generates p) :
    ∃ M : ProjectiveRepresentation 4 ℂ (EuclideanSpace ℂ (Fin 12)),
      ∀ w ∈ wordsUpTo 4 6, M.probability w = wordProbability p maximallyMixed w := by
  exact Bridge.six_step_model_bridge p hp hg

/-- **`L_min = 7`**: for a generating quadruple, seven is the least `L` such that no real,
complex or quaternionic representation (on a Hilbert space in `Type`) reproduces from `e/3` every
word of length at most `L`. -/
theorem least_separating_length (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (hg : Generates p) :
    IsLeast {L : ℕ | (∀ (𝕜 : Type) (H : Type) [RCLike 𝕜] [NormedAddCommGroup H]
        [InnerProductSpace 𝕜 H] [CompleteSpace H] (M : ProjectiveRepresentation 4 𝕜 H),
        ¬ ∀ w ∈ wordsUpTo 4 L, M.probability w = wordProbability p maximallyMixed w) ∧
      (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (S : RightQuaternionicStructure H) (M : QuaternionicRepresentation 4 S),
        ¬ ∀ w ∈ wordsUpTo 4 L, M.probability w = wordProbability p maximallyMixed w)} 7 := by
  exact Bridge.least_separating_bridge p hp hg

/-- **The four-point criterion**, parts (i) and (iii) (Theorem 4.4): `𝒜 ≥ 0`, and `𝒜 > 0`
exactly when the four atoms generate `J`. -/
theorem fourPoint_criterion (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i)) :
    0 ≤ fourPointInvariant p ∧ (0 < fourPointInvariant p ↔ Generates p) := by
  exact Bridge.fourPoint_criterion_bridge p hp

/-- **The rational quadruple `S`**: four atoms with `𝒜 = 1/5832`. -/
theorem quadrupleS_spec :
    (∀ i, IsAtom (quadrupleS i)) ∧ fourPointInvariant quadrupleS = 1 / 5832 := by
  exact Bridge.quadrupleS_spec_bridge

/-- **Three atoms** (Proposition 4.1). Three atoms never generate `J`, and from every state some
representation on `ℂ³` reproduces every word of their tests. (The statement does not record the rank
of the projections.) -/
theorem three_atoms (p : Fin 3 → Albert) (hp : ∀ i, IsAtom (p i)) :
    ¬ Generates p ∧ ∀ ρ, IsDensity ρ →
      ∃ M : ProjectiveRepresentation 3 ℂ (EuclideanSpace ℂ (Fin 3)),
        ∀ w : Word 3, M.probability w = wordProbability p ρ w := by
  exact Bridge.three_atoms_bridge p hp

/-- **Vanishing invariant** (after Corollary 4.11). If four atoms have `𝒜 = 0`, then
from every state some representation on `ℂ⁶` reproduces every word of their tests. -/
theorem zero_invariant_model (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (h0 : fourPointInvariant p = 0) :
    ∀ ρ, IsDensity ρ → ∃ M : ProjectiveRepresentation 4 ℂ (EuclideanSpace ℂ (Fin 6)),
      ∀ w : Word 4, M.probability w = wordProbability p ρ w := by
  exact Bridge.zero_invariant_bridge p hp h0

/-- **The Albert criterion** (Theorem 3.1, for every finite family of atoms).
For atoms `p₁, …, p_n` of `J` each of the following is equivalent to `p₁, …, p_n` not generating
`J`: some unital Jordan subalgebra containing them is special; one family of orthogonal
projections on `ℂ^d`, with `d = 6` or `d = 24`, serves every state, that is, from every state a
representation with these projections and a density-operator state reproduces every word; from
at least one state some real, complex or quaternionic representation, or algebraic model, on a
space in `Type` reproduces every word. -/
theorem albert_criterion {n : ℕ} (p : Fin n → Albert) (hp : ∀ i, IsAtom (p i)) :
    (¬ Generates p ↔ ∃ B : JordanSubalgebra, (∀ i, p i ∈ B.carrier) ∧ B.IsSpecial) ∧
    (¬ Generates p ↔ ∃ d : ℕ, (d = 6 ∨ d = 24) ∧
      ∃ M₀ : ProjectiveRepresentation n ℂ (EuclideanSpace ℂ (Fin d)), ∀ ρ, IsDensity ρ →
        ∃ M : ProjectiveRepresentation n ℂ (EuclideanSpace ℂ (Fin d)),
          M.projection = M₀.projection ∧ M.HasDensityState ∧
          ∀ w : Word n, M.probability w = wordProbability p ρ w) ∧
    (¬ Generates p ↔ ∃ ρ, IsDensity ρ ∧ ¬ NoRepresentationOn.{0} p ρ Set.univ) := by
  exact Bridge.albert_criterion_bridge p hp

/-- **Atoms are the primitive idempotents.** An element of `J` is an atom (an idempotent of trace
one) if and only if it is a primitive idempotent: a nonzero idempotent that is not the sum of two
nonzero orthogonal idempotents (`q ∘ r = 0`). -/
theorem isAtom_iff_primitive (p : Albert) :
    IsAtom p ↔ jordanMul p p = p ∧ p ≠ 0 ∧
      ¬ ∃ q r : Albert, jordanMul q q = q ∧ jordanMul r r = r ∧ q ≠ 0 ∧ r ≠ 0 ∧
        jordanMul q r = 0 ∧ p = q + r := by
  exact Bridge.isAtom_iff_primitive_bridge p

/-- The tetrahedron statistic vanishes for the real operator corner relations, when all overlaps are
positive and the projection at the base is nonzero. -/
theorem tetrahedron_identity
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : Fin 4 → H →L[ℝ] H) (o : OverlapData) (R : TriangleData)
    (j k l m : Fin 4) (Q : Fin 3 → ℝ)
    (hR : CornerRelationsAtOrder P o R j k l m Q)
    (hpos : ∀ x y, x ≠ y → 0 < o x y) (hP : P j ≠ 0) :
    tetrahedronNormalizedAtOrder o R j k l m Q = 0 := by
  exact AlbertSequential.hilbert_tetrahedronNormalized_eq_zero P o R j k l m Q
    ⟨hR.distinct, hR.idempotent, hR.overlap_symmetric, hR.triangle_swap, hR.pair,
      hR.triangle_jkl, hR.triangle_jlm, hR.triangle_jmk, hR.triangle_klm,
      hR.quadruple_klm, hR.quadruple_lmk, hR.quadruple_mkl⟩ hpos hP

/-- The tetrahedron statistic times the product of the six overlaps equals the four-point invariant,
as a polynomial in the thirteen variables, for positive overlaps. -/
theorem tetrahedron_trace_identity (σ : Equiv.Perm (Fin 4))
    (o : OverlapData) (ho : ∀ i j, o i j = o j i)
    (hpos : ∀ i j, i ≠ j → 0 < o i j)
    (R : TriangleData)
    (hR12 : ∀ i j k, R i j k = R j i k) (hR23 : ∀ i j k, R i j k = R i k j)
    (t : Fin 3 → ℝ) :
    tetrahedronStatisticOfTraces σ o R t *
        (o 0 1 * o 0 2 * o 0 3 * o 1 2 * o 1 3 * o 2 3) =
      fourPointTracePoly (o 0 1) (o 0 2) (o 0 3) (o 1 2) (o 1 3) (o 2 3)
        (R 0 1 2) (R 0 1 3) (R 0 2 3) (R 1 2 3) (t 0) (t 1) (t 2) := by
  exact AlbertSequential.prop_Dacal_poly σ o ho hpos R hR12 hR23 t

/-- Any real-linear Jordan homomorphism into a possibly nonunital associative algebra is zero. -/
theorem albert_jordan_hom_eq_zero
    (A : Type v) [NonUnitalRing A] [Module ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (η : Albert →ₗ[ℝ] A)
    (hη : ∀ x y, η (jordanMul x y) = (1 / 2 : ℝ) • (η x * η y + η y * η x)) :
    η = 0 := by
  exact AlbertSequential.albertJordanHom_eq_zero A η hη

/-- A positive margin, the same for every representation, on some word of length at most seven that
begins with "yes" on test `0`. -/
theorem positive_seven_step_margin (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (hA : 0 < fourPointInvariant p) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (M : ProjectiveRepresentation 4 ℝ H),
        ∃ w ∈ yesFirstUpTo 7, δ ≤ |M.probability w - wordProbability p maximallyMixed w|) ∧
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : ProjectiveRepresentation 4 ℂ H),
        ∃ w ∈ yesFirstUpTo 7, δ ≤ |M.probability w - wordProbability p maximallyMixed w|) ∧
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (S : RightQuaternionicStructure H) (M : QuaternionicRepresentation 4 S),
        ∃ w ∈ yesFirstUpTo 7, δ ≤ |M.probability w - wordProbability p maximallyMixed w|) := by
  exact Bridge.positive_seven_step_margin_bridge p hp hA

/-- Seven presses separate from every Albert state, for four atoms with positive invariant, on words
whose first outcome is "yes"; six can match the maximally mixed state. -/
theorem seven_steps_every_state (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
    (hA : 0 < fourPointInvariant p) :
    (∀ ρ, IsDensity ρ →
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (M : ProjectiveRepresentation 4 ℝ H),
        ¬ ∀ w : Word 4, w.length ≤ 7 → w.head?.map Prod.snd = some true →
          M.probability w = wordProbability p ρ w) ∧
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (M : ProjectiveRepresentation 4 ℂ H),
        ¬ ∀ w : Word 4, w.length ≤ 7 → w.head?.map Prod.snd = some true →
          M.probability w = wordProbability p ρ w) ∧
      (∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (S : RightQuaternionicStructure H) (M : QuaternionicRepresentation 4 S),
        ¬ ∀ w : Word 4, w.length ≤ 7 → w.head?.map Prod.snd = some true →
          M.probability w = wordProbability p ρ w)) ∧
    (∃ M : ProjectiveRepresentation 4 ℂ (EuclideanSpace ℂ (Fin 12)),
      ∀ w ∈ wordsUpTo 4 6, M.probability w = wordProbability p maximallyMixed w) := by
  exact Bridge.seven_steps_every_state_bridge p hp hA

end AlbertChallenge
