/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GlennieIdentity.GlennieDefect
public import PaperNormalFormPolynomial
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.CommRing

/-! Complex Hermitian pairings of octonionic dyads. -/

@[expose] public section
noncomputable section

namespace AlbertSequential.ComplexDyad

open Matrix

def component (x : Octonion) : ℂ := ⟨x.1.re, x.1.imI⟩

def h (x y : Octonion) : ℂ := component (octonionMul x (octonionConj y))

def Q (v : Fin 3 → Octonion) : ComplexMatrix3 := fun k l => h (v k) (v l)

def amplitude (a : Fin 3 → ℂ) (v : Fin 3 → Octonion) : Octonion :=
  ∑ k, octonionMul (complexToOctonion (star (a k))) (v k)

def dyad (a : Fin 3 → ℂ) : Albert := octDyad (complexToOctonion ∘ a)

def overlap (a b : Fin 3 → ℂ) : ℂ := ∑ k, star (a k) * b k

def mixed (x : Octonion) (z : ℂ) (y : Octonion) : ℝ :=
  octonionReal (octonionMul (octonionMul (octonionConj x) (complexToOctonion z)) y)

private theorem slice_expand (z : ℂ) :
    complexToOctonion z = octonionScalar z.re + z.im • octI := by
  change ((⟨z.re, z.im, 0, 0⟩ : Quaternion ℝ), (0 : Quaternion ℝ)) =
    ((⟨z.re, 0, 0, 0⟩ : Quaternion ℝ) + z.im • ⟨0, 1, 0, 0⟩, 0 + z.im • 0)
  simp

theorem two_complex_associate (a b : ℂ) (x : Octonion) :
    octAssociator (complexToOctonion a) (complexToOctonion b) x = 0 ∧
    octAssociator (complexToOctonion a) x (complexToOctonion b) = 0 ∧
    octAssociator x (complexToOctonion a) (complexToOctonion b) = 0 := by
  rw [slice_expand a, slice_expand b]
  simp [ octAssociator_add_left, octAssociator_add_mid,
    octAssociator_add_right, octAssociator_smul_left, octAssociator_smul_mid,
    octAssociator_smul_right, octAssociator_scalar_left, octAssociator_scalar_mid,
    octAssociator_scalar_right, octAssociator_self_left, octAssociator_self_right,
    octAssociator_self_outer]

theorem hermitian_pairing (x y : Octonion) (z : ℂ) :
    h x y = ⟨octDot x y, octDot x (octonionMul octI y)⟩ ∧
    h (octonionMul (complexToOctonion z) x) y = z * h x y ∧
    h x (octonionMul (complexToOctonion z) y) = h x y * star z ∧
    h y x = star (h x y) ∧ h x x = (octNormSq x : ℂ) ∧
    (component x = 0 → component (octonionMul octI x) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [h, component, octI, octDot, octonionReal,
      octonionMul, octonionConj]
    ring
  · apply Complex.ext <;> simp [h, component, octonionMul, octonionConj,
      Complex.mul_re, Complex.mul_im] <;> ring
  · apply Complex.ext <;> simp [h, component, octonionMul, octonionConj,
      Complex.mul_re, Complex.mul_im] <;> ring
  · apply Complex.ext <;> simp [h, component, octonionMul, octonionConj] <;> ring
  · apply Complex.ext <;> simp [h, component, octNormSq, octDot, octonionReal,
      octonionMul, octonionConj]
    ring
  · intro hx
    have hr := congrArg Complex.re hx
    have hi := congrArg Complex.im hx
    change x.1.re = 0 at hr
    change x.1.imI = 0 at hi
    apply Complex.ext <;> simp [component, octonionMul, octI, hr, hi]

theorem projection_eq_Q (v : Fin 3 → Octonion) :
    (windowProj standardComplexWindow (octDyad v) : ComplexMatrix3) = Q v := by
  let G : Hermitian3 := ⟨Q v, by
    ext i j
    exact congrArg star ((hermitian_pairing (v i) (v j) 1).2.2.2.1) |>.trans (star_star _)⟩
  change _ = (G : ComplexMatrix3)
  apply congrArg (fun M : Hermitian3 => (M : ComplexMatrix3))
  apply standardComplexWindow.injective
  rw [AppF.standardComplexWindow_embedding_windowProj, standardComplexWindow_apply]
  apply Prod.ext
  · funext i
    rfl
  · funext i
    fin_cases i <;> rfl

private theorem h_add_left (x y z : Octonion) : h (x + y) z = h x z + h y z := by
  unfold h
  rw [octonionMul_add_left]
  rfl

private theorem h_add_right (x y z : Octonion) : h x (y + z) = h x y + h x z := by
  unfold h
  rw [octonionConj_add, octonionMul_add_right]
  rfl

theorem matrix_coefficient (v : Fin 3 → Octonion) (a b : Fin 3 → ℂ) :
    overlap b ((Q v).mulVec a) = h (amplitude b v) (amplitude a v) := by
  simp only [overlap, amplitude, Matrix.mulVec, dotProduct, Q, Fin.sum_univ_three,
    h_add_left, h_add_right, (hermitian_pairing _ _ _).2.1, (hermitian_pairing _ _ _).2.2.1,
    star_star]
  ring

private def outer (a b : Fin 3 → ℂ) : ComplexMatrix3 := Matrix.vecMulVec a (star b)

private def hermDyad (a : Fin 3 → ℂ) : Hermitian3 :=
  ⟨outer a a, by
    ext i j
    change star (a j * star (a i)) = _
    simp [outer, Matrix.vecMulVec, mul_comm]⟩

private theorem embedded_dyad (a : Fin 3 → ℂ) :
    standardComplexWindow.embedding (hermDyad a) = dyad a := by
  rw [standardComplexWindow_apply]
  apply Prod.ext
  · funext i
    change (a i * star (a i)).re = _
    simp [dyad, octDyad, octNormSq, octDot, octonionMul, octonionConj, octonionReal,
      Complex.mul_re]
  · funext i
    fin_cases i <;> apply Prod.ext <;> apply Quaternion.ext <;>
      simp [dyad, complexHermToAlbert, hermDyad, outer, Matrix.vecMulVec, octDyad,
        octonionMul, octonionConj, Complex.mul_re, Complex.mul_im]

private theorem outer_mul (a b c d : Fin 3 → ℂ) :
    outer a b * outer c d = overlap b c • outer a d := by
  unfold outer
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  rfl

private theorem trace_outer (v : Fin 3 → Octonion) (a b : Fin 3 → ℂ) :
    Matrix.trace (Q v * outer a b) = h (amplitude b v) (amplitude a v) := by
  rw [outer, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  exact matrix_coefficient v a b

private theorem mixed_eq (x : Octonion) (z : ℂ) (y : Octonion) :
    mixed x z y = (z * h y x).re := by
  simp [mixed, h, component, octonionReal, octonionMul, octonionConj,
    Complex.mul_re]
  ring

private theorem overlap_swap (a b : Fin 3 → ℂ) : overlap b a = star (overlap a b) := by
  simp [overlap, star_sum, mul_comm]

theorem dyad_traces (v : Fin 3 → Octonion) (a b c : Fin 3 → ℂ) :
    tracePairing (octDyad v) (dyad a) = octNormSq (amplitude a v) ∧
    tracePairing (octDyad v) (jordanMul (dyad a) (dyad b)) =
      mixed (amplitude a v) (overlap a b) (amplitude b v) ∧
    tracePairing (octDyad v) (jordanMul (jordanMul (dyad a) (dyad b)) (dyad c)) =
      (mixed (amplitude a v) (overlap a b * overlap b c) (amplitude c v) +
       mixed (amplitude b v) (overlap b a * overlap a c) (amplitude c v)) / 2 := by
  let W := standardComplexWindow
  obtain ⟨AB, hAB⟩ := W.product_closed (hermDyad a) (hermDyad b)
  obtain ⟨ABC, hABC⟩ := W.product_closed AB (hermDyad c)
  have hj := W.preserves_product (hermDyad a) (hermDyad b) AB hAB
  have hk := W.preserves_product AB (hermDyad c) ABC hABC
  change (AB : ComplexMatrix3) = (1 / 2 : ℝ) • (outer a a * outer b b + outer b b * outer a a) at hAB
  change (ABC : ComplexMatrix3) = (1 / 2 : ℝ) • ((AB : ComplexMatrix3) * outer c c +
    outer c c * (AB : ComplexMatrix3)) at hABC
  rw [← embedded_dyad a, ← embedded_dyad b, ← embedded_dyad c, ← hj, ← hk,
    ← windowProj_tracePairing, ← windowProj_tracePairing, ← windowProj_tracePairing]
  change _ ∧ _ ∧ _
  simp only [W, projection_eq_Q]
  change (Matrix.trace (Q v * outer a a)).re = _ ∧ _ ∧ _
  rw [trace_outer, (hermitian_pairing (amplitude a v) (amplitude a v) 1).2.2.2.2.1]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hAB]
    simp only [outer_mul, mul_smul_comm, mul_add, Matrix.trace_smul, Matrix.trace_add,
      trace_outer, smul_eq_mul, mixed_eq, overlap_swap a b,
      (hermitian_pairing (amplitude b v) (amplitude a v) 1).2.2.2.1]
    simp [Complex.mul_re]
    ring
  · rw [hABC, hAB]
    simp only [outer_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, Matrix.trace_smul,
      Matrix.trace_add, trace_outer, smul_eq_mul, mixed_eq, overlap_swap a c, overlap_swap b c,
      overlap_swap a b, (hermitian_pairing (amplitude c v) (amplitude a v) 1).2.2.2.1,
      (hermitian_pairing (amplitude c v) (amplitude b v) 1).2.2.2.1]
    simp [Complex.mul_re, Complex.mul_im]
    ring

def delta (X Y : Octonion) : ℝ :=
  octNormSq (AppF.projPerp X) * octNormSq (AppF.projPerp Y) -
    Complex.normSq (h (AppF.projPerp X) (AppF.projPerp Y))

private theorem perp_coords (x : Octonion) :
    AppF.projPerp x = (⟨0, 0, x.1.imJ, x.1.imK⟩, x.2) := by
  change (x.1 - ⟨x.1.re, x.1.imI, 0, 0⟩, x.2 - 0) = _
  apply Prod.ext
  · apply Quaternion.ext <;> simp
  · simp

private theorem assoc_coords (x y z : Octonion) :
    octAssociator x y z =
      let a := octonionMul (octonionMul x y) z
      let b := octonionMul x (octonionMul y z)
      (a.1 - b.1, a.2 - b.2) := rfl

theorem delta_eq_associator (X Y : Octonion) :
    delta X Y = (1 / 4 : ℝ) * octNormSq (octAssociator octI X Y) := by
  unfold delta
  rw [assoc_coords]
  simp only [perp_coords, h, component, Complex.normSq_apply,
    octI, octNormSq, octDot, octonionReal, octonionMul, octonionConj]
  simp
  ring

theorem invariant_eq_delta (B₀ B₁ C₀ C₁ C₂ C₃ D₀ : ℝ) (X Y : Octonion) :
    fourPointInvariant (sparseFourConfigOct B₀ B₁ C₀ C₁ C₂ C₃ D₀ X Y) =
      B₀ ^ 2 * B₁ ^ 4 * C₀ ^ 2 * C₂ ^ 2 * C₃ ^ 2 * D₀ ^ 2 * delta X Y := by
  rw [delta_eq_associator, sparseFourConfigOct_fourPointInvariant]
  ring

theorem delta_quaternionic (X Y : Quaternion ℝ) : delta (X, 0) (Y, 0) = 0 := by
  erw [delta_eq_associator (X, 0) (Y, 0), assoc_coords octI (X, 0) (Y, 0)]
  simp [octI, octonionMul, octNormSq, octDot, octonionReal, octonionConj, mul_assoc]

theorem delta_normal_shape (x₀ x₁ x₂ y₀ y₁ y₂ y₃ y₄ : ℝ) :
    delta (octonionScalar x₀ + x₁ • octI + x₂ • octJ)
      (octonionScalar y₀ + y₁ • octI + y₂ • octJ + y₃ • octK + y₄ • octL) =
      x₂ ^ 2 * y₄ ^ 2 := by
  let Y := octonionScalar y₀ + y₁ • octI + y₂ • octJ + y₃ • octK + y₄ • octL
  have H := sparseFourConfig_fourPointInvariant 1 1 1 0 1 1 1 x₀ x₁ x₂ y₀ y₁ y₂ y₃ y₄
  change fourPointInvariant (sparseFourConfigOct 1 1 1 0 1 1 1
    (octonionScalar x₀ + x₁ • octI + x₂ • octJ) Y) = _ at H
  rw [invariant_eq_delta] at H
  simpa [Y] using H

/-- The Hermitian Gram determinant, over the rational coordinate polynomial ring. -/
def deltaPolynomial : NormalFormPolynomial.Coeffs :=
  let X := NormalFormPolynomial.coordX MvPolynomial.X
  let Y := NormalFormPolynomial.coordY MvPolynomial.X
  let perp (x : NormalFormPolynomial.Oct NormalFormPolynomial.Coeffs) :
      NormalFormPolynomial.Oct NormalFormPolynomial.Coeffs :=
    (⟨0, 0, x.1.imJ, x.1.imK⟩, x.2)
  let p := NormalFormPolynomial.mul (perp X) (NormalFormPolynomial.conj (perp Y))
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 ^ 2 *
    MvPolynomial.X 4 ^ 2 * MvPolynomial.X 5 ^ 2 * MvPolynomial.X 6 ^ 2 *
    (NormalFormPolynomial.normSq (perp X) * NormalFormPolynomial.normSq (perp Y) -
      (p.1.re ^ 2 + p.1.imI ^ 2))

theorem normal_form_polynomial_delta : NormalFormPolynomial.tracePolynomial = deltaPolynomial := by
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (FaithfulSMul.algebraMap_injective ℚ ℝ)
  apply MvPolynomial.funext
  intro v
  erw [MvPolynomial.eval_map, MvPolynomial.eval_map, NormalFormPolynomial.eval_tracePolynomial,
    invariant_eq_delta]
  unfold delta
  erw [perp_coords (NormalFormPolynomial.coordX v), perp_coords (NormalFormPolynomial.coordY v)]
  change _ = MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) v deltaPolynomial
  simp [deltaPolynomial, h, component, Complex.normSq_apply, NormalFormPolynomial.coordX,
    NormalFormPolynomial.coordY, NormalFormPolynomial.coordOct, NormalFormPolynomial.normSq,
    NormalFormPolynomial.mul, NormalFormPolynomial.conj, octNormSq, octDot, octonionReal,
    octonionMul, octonionConj, pow_two]

def lowerGram (X Y : Octonion) : ComplexMatrix3 :=
  let x := AppF.projPerp X
  let y := AppF.projPerp Y
  !![0, 0, 0; 0, (octNormSq x : ℂ), h x y; 0, h y x, (octNormSq y : ℂ)]

theorem projected_normal_form (D : ℝ) (X Y : Octonion) :
    let v := ![octonionScalar D, X, Y]
    let u : Fin 3 → ℂ := ![(D : ℂ), component X, component Y]
    (windowProj standardComplexWindow (octDyad v) : ComplexMatrix3) =
      Matrix.vecMulVec u (fun k => star (u k)) + lowerGram X Y ∧
    (windowProj standardComplexWindow (octDyad v) : ComplexMatrix3).det =
      ((D ^ 2 * delta X Y : ℝ) : ℂ) := by
  dsimp only
  rw [projection_eq_Q]
  have split (x y : Octonion) :
      h x y = component x * star (component y) + h (AppF.projPerp x) (AppF.projPerp y) := by
    apply Complex.ext <;> simp [h, component, perp_coords,
      octonionMul, octonionConj, Complex.mul_re, Complex.mul_im] <;> ring
  have lhs (x : Octonion) : h (octonionScalar D) x = (D : ℂ) * star (component x) := by
    apply Complex.ext <;> simp [h, component, octonionMul, octonionConj, octonionScalar,
      Complex.mul_re, Complex.mul_im]
  have rhs (x : Octonion) : h x (octonionScalar D) = component x * (D : ℂ) := by
    rw [(hermitian_pairing (octonionScalar D) x 1).2.2.2.1, lhs, star_mul, star_star]
    simp
  have hn (x : Octonion) : h x x = (octNormSq x : ℂ) :=
    (hermitian_pairing x x 1).2.2.2.2.1
  have hm : Q ![octonionScalar D, X, Y] =
      Matrix.vecMulVec ![(D : ℂ), component X, component Y]
        (fun k => star (![(D : ℂ), component X, component Y] k)) + lowerGram X Y := by
    have sd (x : Octonion) : h x x = component x * star (component x) +
        (octNormSq (AppF.projPerp x) : ℂ) := by
      rw [← hn (AppF.projPerp x)]
      exact split x x
    have dcomponent : component (octonionScalar D) = (D : ℂ) := by rfl
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.vecMulVec, lowerGram, lhs, rhs, dcomponent] <;>
      first | exact (split _ _) | exact sd _
  refine ⟨hm, ?_⟩
  rw [hm, Matrix.det_fin_three]
  simp [Matrix.vecMulVec, lowerGram, delta, (hermitian_pairing (AppF.projPerp X)
    (AppF.projPerp Y) 1).2.2.2.1, Complex.normSq_eq_conj_mul_self]
  ring

end AlbertSequential.ComplexDyad
