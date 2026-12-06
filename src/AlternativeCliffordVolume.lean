/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LocalVolume
public import OctonionicHolonomyAlgebra
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace AlbertSequential.AlternativeCliffordVolume

variable {A : Type*} [NonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]

/-- The alternating volume of three generators, with the products associated to the left. -/
def volume (x y z : A) : A := (1/2 : ℝ) • (x * y * z - z * y * x)

/-- The expansion of the volume in a real alternative algebra. -/
theorem expand (x y z : A) (u v w : ℝ)
    (rightAlt : ∀ a b : A, a * b * b = a * (b * b))
    (hxy : x * y + y * x = (-2*u) • (1:A))
    (hxz : x * z + z * x = (-2*v) • (1:A))
    (hyz : y * z + z * y = (-2*w) • (1:A)) :
    volume x y z = x * y * z + w • x - v • y + u • z := by
  have h₂ := rightAlt y (z+x)
  simp only [add_mul, mul_add, rightAlt] at h₂
  have h₃ := congrArg (fun a : A => a * z) hxy
  have h₄ := congrArg (fun a : A => y * a) hxz
  have h₅ := congrArg (fun a : A => a * x) hyz
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h₃ h₄ h₅
  unfold volume
  linear_combination (norm := module) (1/2 : ℝ) • (h₂ - h₃ + h₄ - h₅)

/-- Norm, real and imaginary parts of the volume of three imaginary octonions. -/
theorem octonion (x y z : Octonion)
    (hx : octonionReal x = 0) (hy : octonionReal y = 0) (hz : octonionReal z = 0) :
    let Γ := (1/2 : ℝ) • (octonionMul (octonionMul x y) z - octonionMul (octonionMul z y) x)
    let n : Fin 3 → Octonion := ![x,y,z]
    octNormSq Γ = (Matrix.of fun i j => octDot (n i) (n j)).det ∧
      octonionReal Γ = octonionReal (octonionMul (octonionMul x y) z) ∧
      octIm Γ = (1/2 : ℝ) • octAssociator x y z := by
  let t := octonionMul (octonionMul x y) z
  let s := octonionMul x (octonionMul y z)
  let g := (1/2 : ℝ) • (t + octonionConj s)
  have hrev : octonionConj s = -octonionMul (octonionMul z y) x := by
    simp only [s, octonionConj_mul, octonionConj_eq_neg_of_real_zero hx,
      octonionConj_eq_neg_of_real_zero hy, octonionConj_eq_neg_of_real_zero hz,
      octonionMul_neg_left, octonionMul_neg_right, neg_neg]
  dsimp only
  rw [sub_eq_add_neg, ← hrev]
  have hre : octonionReal t = octonionReal s := octonionReal_mul_associative x y z
  have hr : octonionReal g = octonionReal t := by
    simp only [g, octonionReal_smul, octonionReal_add, octonionReal_conj, ← hre]
    ring
  have hi : octIm g = (1/2 : ℝ) • octAssociator x y z := by
    have ha : octIm (t-s) = t-s := (octIm_eq_self_iff _).mpr (octonionReal_octAssociator x y z)
    rw [octIm_sub] at ha
    dsimp only [g]
    rw [octIm_smul, octIm_add, octIm_conjugate, ← sub_eq_add_neg, ha]
    rfl
  refine ⟨?_, hr, hi⟩
  change octNormSq g = _
  have hn : octNormSq g = octonionReal g ^ 2 + octNormSq (octIm g) := by
    conv_lhs =>
      rw [← octDot_self, oct_eq_scalar_add_octIm g, octDot_add_left, octDot_add_right,
        octDot_add_right, octDot_scalar_octIm, octDot_comm (octIm g) (octonionScalar _),
        octDot_scalar_octIm, octDot_scalar_left, octonionReal_scalar, octDot_self]
    ring
  rw [hn, hr, hi, octNormSq_smul, real_imaginary_octonion_triple hx hy hz]
  have hh := harvey_lawson_for_holonomies x y z
  simp only [(octIm_eq_self_iff _).mpr hx, (octIm_eq_self_iff _).mpr hy,
    (octIm_eq_self_iff _).mpr hz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hh
  change (Matrix.of fun i j => octDot (![x,y,z] i) (![x,y,z] j)).det -
    octDot (octCross x y) z ^ 2 = _ at hh
  nlinarith only [hh]

private theorem swapFirst (x y z : A) (u : ℝ)
    (alt : ∀ a b : A, a*b*b = a*(b*b))
    (h : x*y+y*x = u • (1:A)) : volume y x z = -volume x y z := by
  have h₁ := alt z (x+y)
  simp only [mul_add, add_mul, alt] at h₁
  have h₂ := congrArg (fun a : A => a*z) h
  have h₃ := congrArg (fun a : A => z*a) h
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h₂ h₃
  unfold volume
  linear_combination (norm := module) (1/2 : ℝ) • (h₂ - h₁ - h₃)

omit [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] in
private theorem reverse (x y z : A) : volume z y x = -volume x y z := by
  unfold volume
  module

/-- The anticommutators and alternating volume under an arbitrary change of generators. -/
theorem changeBasis (N : Fin 3 → A) (M L : Matrix (Fin 3) (Fin 3) ℝ)
    (alt : ∀ a b : A, a*b*b = a*(b*b))
    (rel : ∀ i j, N i*N j + N j*N i = (-2 * M i j) • (1:A)) :
    let N' := fun i => ∑ j, L i j • N j
    (∀ i j, N' i * N' j + N' j * N' i = (-2 * (L * M * L.transpose) i j) • (1:A)) ∧
      volume (N' 0) (N' 1) (N' 2) = L.det • volume (N 0) (N 1) (N 2) := by
  dsimp only
  constructor
  · intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm]
    linear_combination (norm := module)
      (L i 0 * L j 0) • rel 0 0 +
      (L i 0 * L j 1) • rel 0 1 +
      (L i 0 * L j 2) • rel 0 2 +
      (L i 1 * L j 0) • rel 1 0 +
      (L i 1 * L j 1) • rel 1 1 +
      (L i 1 * L j 2) • rel 1 2 +
      (L i 2 * L j 0) • rel 2 0 +
      (L i 2 * L j 1) • rel 2 1 +
      (L i 2 * L j 2) • rel 2 2
  · have sw (i j k : Fin 3) := swapFirst (N i) (N j) (N k) _ alt (rel i j)
    have rev (i j k : Fin 3) := reverse (N i) (N j) (N k)
    have diag (i k : Fin 3) : volume (N i) (N i) (N k) = 0 := by
      linear_combination (norm := module) (1/2 : ℝ) • sw i i k
    have endDiag (i k : Fin 3) : volume (N k) (N i) (N i) = 0 := by
      rw [rev i i k, diag, neg_zero]
    have midDiag (i k : Fin 3) : volume (N i) (N k) (N i) = 0 := by
      simp [volume]
    have cyclic₁ : volume (N 1) (N 2) (N 0) = volume (N 0) (N 1) (N 2) := by
      rw [sw 2 1 0, rev 0 1 2, neg_neg]
    have cyclic₂ : volume (N 2) (N 0) (N 1) = volume (N 0) (N 1) (N 2) := by
      rw [rev 1 0 2, sw 0 1 2, neg_neg]
    have distribute (a b c : Fin 3 → ℝ) :
        volume (∑ i, a i • N i) (∑ j, b j • N j) (∑ k, c k • N k) =
        ∑ i, ∑ j, ∑ k, (a i * b j * c k) • volume (N i) (N j) (N k) := by
      simp only [Fin.sum_univ_three, volume, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
        smul_sub, smul_smul, smul_add]
      module
    rw [distribute, Matrix.det_fin_three]
    simp only [Fin.sum_univ_three, diag, midDiag, endDiag, cyclic₁, cyclic₂, sw 0 1 2,
      rev 0 1 2, sw 2 0 1, smul_zero, add_zero, zero_add]
    module

/-- The associative volume squares to the determinant, with no positivity assumption. -/
theorem square {B : Type*} [Ring B] [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (N : Fin 3 → B) (M : Matrix (Fin 3) (Fin 3) ℝ) (sym : M.IsSymm)
    (rel : ∀ i j, N i * N j + N j * N i = (-2 * M i j) • (1:B)) :
    volume (N 0) (N 1) (N 2) * volume (N 0) (N 1) (N 2) = M.det • (1:B) := by
  have sq (i : Fin 3) : N i * N i = (-M i i) • (1:B) := by
    linear_combination (norm := module) (1/2 : ℝ) • rel i i
  have anti (i j : Fin 3) : N i * N j + N j * N i = (2 * -M i j) • (1:B) := by
    simpa only [mul_neg, neg_mul] using rel i j
  have hv := localUnit_volume_eq_half_reverse (1:B) (N 0) (N 1) (N 2)
    (-M 0 1) (-M 0 2) (-M 1 2) (one_mul _) (mul_one _) (one_mul _)
    (anti 0 1) (anti 0 2) (anti 1 2)
  have hs := localUnit_volume_square (1:B) (N 0) (N 1) (N 2) (-M 0 0) (-M 1 1) (-M 2 2)
    (-M 0 1) (-M 0 2) (-M 1 2) (mul_one _) (one_mul _) (mul_one _) (one_mul _)
    (sq 0) (sq 1) (sq 2) (anti 0 1) (anti 0 2) (anti 1 2)
  dsimp only at hs
  rw [volume, ← hv, hs, Matrix.det_fin_three, sym.apply 0 1, sym.apply 0 2, sym.apply 1 2]
  congr 1
  ring


end AlbertSequential.AlternativeCliffordVolume
