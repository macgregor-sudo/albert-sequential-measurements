/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OctonionGeometry
public import LengthSeven.AlgebraicWalkSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The twisted octonionic comparison form for the length-seven certificate. -/
@[expose] public section
noncomputable section
namespace AlbertSequential.OctonionicWalkComparison

abbrev Frames := Fin 4 → Octonion

/-- The parameters are the normalized affine coordinates in the chart
with columns (1,b,0), (1,c,t), (1,x,y). -/
structure Chart where
  b : ℝ
  c : Octonion
  t : ℝ
  x : Octonion
  y : Octonion

namespace Chart

def edges (d : Chart) : Fin 3 → Octonion :=
  ![octOne + d.b • d.c,
    octOne + octonionMul (octonionConj d.c) d.x + d.t • d.y,
    octOne + d.b • octonionConj d.x]

def mass (d : Chart) : Fin 4 → ℝ :=
  ![1, 1 + d.b ^ 2, 1 + octNormSq d.c + d.t ^ 2, 1 + octNormSq d.x + octNormSq d.y]

def ghost (d : Chart) : Octonion :=
  (-(1/2) : ℝ) • octAssociator (d.edges 0) (d.edges 1) (d.edges 2)

def reflection (d : Chart) (a : Octonion) : Octonion :=
  a - (2 * octDot a d.ghost / octNormSq d.ghost) • d.ghost

theorem reflection_selfAdjoint (d : Chart) (a b : Octonion) :
    octDot (d.reflection a) b = octDot a (d.reflection b) := by
  simp only [reflection, octDot_sub_left, octDot_sub_right, octDot_smul_left, octDot_smul_right]
  rw [octDot_comm d.ghost b]
  ring

theorem reflection_fixed (d : Chart) (a : Octonion) (h : octDot a d.ghost = 0) :
    d.reflection a = a := by simp [reflection, h]

theorem reflection_involutive (d : Chart) (h : octNormSq d.ghost ≠ 0) (a : Octonion) :
    d.reflection (d.reflection a) = a := by
  simp only [reflection, octDot_sub_left, octDot_smul_left, octDot_self]
  have eq : 2 * (octDot a d.ghost - 2 * octDot a d.ghost / octNormSq d.ghost *
      octNormSq d.ghost) / octNormSq d.ghost = -(2 * octDot a d.ghost / octNormSq d.ghost) := by
    field_simp
    ring
  rw [eq, neg_smul]
  abel

def transition (d : Chart) : Fin 4 → Fin 4 → Octonion → Octonion :=
  let f := fun (i : Fin 3) a => octonionMul (d.edges i) (d.reflection a)
  let r := fun (i : Fin 3) a => d.reflection (octonionMul (octonionConj (d.edges i)) a)
  ![![id, id, id, id],
    ![id, (d.mass 1 • ·), f 0, r 2],
    ![id, r 0, (d.mass 2 • ·), f 1],
    ![id, f 2, r 1, (d.mass 3 • ·)]]

def form (d : Chart) (F G : Frames) : ℝ :=
  ∑ i, ∑ j, octDot (F i) (d.transition i j (G j))

def projection (d : Chart) (i : Fin 4) (F : Frames) : Frames :=
  Pi.single i ((d.mass i)⁻¹ • ∑ j, d.transition i j (F j))

def path (d : Chart) (w : List (Fin 4)) : Frames :=
  w.foldl (fun F i => d.projection i F) (Pi.single 0 octOne)

theorem reflection_add (d : Chart) (a b : Octonion) :
    d.reflection (a + b) = d.reflection a + d.reflection b := by
  simp only [reflection, octDot_add_left, mul_add, add_div, add_smul]
  abel

theorem reflection_smul (d : Chart) (a : Octonion) (r : ℝ) :
    d.reflection (r • a) = r • d.reflection a := by
  simp only [reflection, octDot_smul_left, smul_sub, smul_smul]
  congr 2
  ring

theorem transition_adjoint (d : Chart) (i j : Fin 4) (a b : Octonion) :
    octDot (d.transition i j a) b = octDot a (d.transition j i b) := by
  fin_cases i <;> fin_cases j <;>
    simp [transition, octDot_smul_left, octDot_smul_right, octDot_mul_left,
      reflection_selfAdjoint, octonionConj_conj]

theorem transition_add (d : Chart) (i j : Fin 4) (a b : Octonion) :
    d.transition i j (a + b) = d.transition i j a + d.transition i j b := by
  fin_cases i <;> fin_cases j <;>
    simp [transition, reflection_add, octonionMul_add_right, smul_add]

theorem transition_smul (d : Chart) (i j : Fin 4) (r : ℝ) (a : Octonion) :
    d.transition i j (r • a) = r • d.transition i j a := by
  fin_cases i <;> fin_cases j <;>
    simp [transition, reflection_smul, octonionMul_smul_right, smul_comm _ r]

theorem mass_pos (d : Chart) (i : Fin 4) : 0 < d.mass i := by
  have hc := octNormSq_nonneg d.c
  have hx := octNormSq_nonneg d.x
  have hy := octNormSq_nonneg d.y
  fin_cases i <;> simp [mass] <;> nlinarith [sq_nonneg d.b, sq_nonneg d.t]

theorem transition_diag (d : Chart) (i : Fin 4) (a : Octonion) :
    d.transition i i a = d.mass i • a := by
  fin_cases i <;> simp [transition, mass]

theorem form_symm (d : Chart) (F G : Frames) : d.form F G = d.form G F := by
  unfold form
  rw [Finset.sum_comm]
  congr 1
  ext j
  congr 1
  ext i
  rw [octDot_comm, transition_adjoint]

def transitionMap (d : Chart) (i j : Fin 4) : Octonion →ₗ[ℝ] Octonion where
  toFun := d.transition i j
  map_add' := d.transition_add i j
  map_smul' := d.transition_smul i j

def row (d : Chart) (i : Fin 4) : Frames →ₗ[ℝ] Octonion :=
  ∑ j, (d.transitionMap i j).comp (LinearMap.proj j)

private theorem row_apply (d : Chart) (i : Fin 4) (F : Frames) :
    d.row i F = ∑ j, d.transition i j (F j) := by
  simp [row, transitionMap, LinearMap.sum_apply]

private theorem transition_zero (d : Chart) (i j : Fin 4) :
    d.transition i j 0 = 0 := (d.transitionMap i j).map_zero

private theorem dot_sum {ι : Type} (s : Finset ι) (f : ι → Octonion) (a : Octonion) :
    octDot a (∑ i ∈ s, f i) = ∑ i ∈ s, octDot a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [octDot_zero_right]
  | insert i s h ih => simp [h, octDot_add_right, ih]

private theorem form_row (d : Chart) (F G : Frames) :
    d.form F G = ∑ i, octDot (F i) (d.row i G) := by
  simp [form, row_apply, dot_sum]

theorem form_add_left (d : Chart) (F G H : Frames) :
    d.form (F + G) H = d.form F H + d.form G H := by
  simp [form_row, octDot_add_left, Finset.sum_add_distrib]

theorem form_smul_left (d : Chart) (r : ℝ) (F G : Frames) :
    d.form (r • F) G = r * d.form F G := by
  simp [form_row, octDot_smul_left, Finset.mul_sum]

def formLinear (d : Chart) : Frames →ₗ[ℝ] Frames →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ d.form d.form_add_left d.form_smul_left
    (by intro x y z; rw [form_symm, form_add_left, d.form_symm y x, d.form_symm z x])
    (by intro r x y; rw [form_symm, form_smul_left, d.form_symm y x]; rfl)

def projectionLinear (d : Chart) (i : Fin 4) : Frames →ₗ[ℝ] Frames :=
  (LinearMap.single ℝ _ i).comp ((d.mass i)⁻¹ • d.row i)

theorem projectionLinear_apply (d : Chart) (i : Fin 4) (F : Frames) :
    d.projectionLinear i F = d.projection i F := by
  simp [projectionLinear, projection, row_apply]

private theorem row_single (d : Chart) (i j : Fin 4) (x : Octonion) :
    d.row i (Pi.single j x) = d.transition i j x := by
  classical
  rw [row_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk, transition_zero]
  · simp

theorem projection_idem (d : Chart) (i : Fin 4) (F : Frames) :
    d.projection i (d.projection i F) = d.projection i F := by
  simp only [projection, ← row_apply, row_single, transition_diag, smul_smul]
  rw [mul_inv_cancel₀ (d.mass_pos i).ne', mul_one]

private theorem form_single (d : Chart) (i : Fin 4) (x : Octonion) (F : Frames) :
    d.form (Pi.single i x) F = octDot x (d.row i F) := by
  classical
  rw [form_row, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h, octDot_zero_left]
  · simp

theorem projection_selfAdjoint (d : Chart) (i : Fin 4) (F G : Frames) :
    d.form (d.projection i F) G = d.form F (d.projection i G) := by
  rw [d.form_symm F]
  simp only [projection, ← row_apply, form_single, octDot_smul_left]
  rw [octDot_comm]

def walkSpace (d : Chart) : LengthSeven.AlgebraicWalkSpace Frames where
  form := d.formLinear
  symm := d.form_symm
  P := d.projectionLinear
  idem := by intro i F; simpa only [projectionLinear_apply] using d.projection_idem i F
  selfAdj := by intro i F G; simp only [projectionLinear_apply]; exact d.projection_selfAdjoint i F G
  ξ := Pi.single 0 octOne
  fixA := by
    rw [projectionLinear_apply]
    change (Pi.single (M := fun _ : Fin 4 => Octonion) 0 ((d.mass 0)⁻¹ • d.row 0 (Pi.single 0 octOne))) = _
    rw [row_single]; simp [transition, mass]
  unit := by
    change d.form _ _ = 1
    rw [form_single, row_single]
    change octDot (octonionScalar 1) (octonionScalar 1) = 1
    rw [octDot_scalar_left, octonionReal_scalar, one_mul]

/-- Squared lengths of the unnormalized edge products, including the edges at `A`. -/
def edgeWeight (d : Chart) : Fin 4 → Fin 4 → ℝ :=
  let n := fun i => octNormSq (d.edges i)
  ![![1, 1, 1, 1], ![1, d.mass 1 ^ 2, n 0, n 2],
    ![1, n 0, d.mass 2 ^ 2, n 1], ![1, n 2, n 1, d.mass 3 ^ 2]]

theorem transition_roundTrip (d : Chart) (h : octNormSq d.ghost ≠ 0) (i j : Fin 4)
    (x : Octonion) : d.transition i j (d.transition j i x) = d.edgeWeight i j • x := by
  fin_cases i <;> fin_cases j <;>
    simp [transition, edgeWeight, reflection_involutive _ h, reflection_smul,
      octMul_left_conj_cancel, octMul_conj_left_cancel, smul_smul, pow_two]

theorem projection_single (d : Chart) (i j : Fin 4) (x : Octonion) :
    d.projection i (Pi.single j x) =
      Pi.single i ((d.mass i)⁻¹ • d.transition i j x) := by
  change Pi.single (M := fun _ : Fin 4 => Octonion) i
    ((d.mass i)⁻¹ • d.row i (Pi.single j x)) = _
  rw [row_single]

def overlap (d : Chart) (i j : Fin 4) : ℝ :=
  (d.mass i)⁻¹ * (d.mass j)⁻¹ * d.edgeWeight i j

/-- The two-test corner identity holds on the full space of four copies of the octonions. -/
theorem projection_roundTrip (d : Chart) (h : octNormSq d.ghost ≠ 0)
    (i j : Fin 4) (F : Frames) :
    d.projection i (d.projection j (d.projection i F)) = d.overlap i j • d.projection i F := by
  let a := (d.mass i)⁻¹ • d.row i F
  change d.projection i (d.projection j (Pi.single i a)) = d.overlap i j • Pi.single i a
  rw [projection_single, projection_single, transition_smul, transition_roundTrip _ h]
  ext k
  by_cases hk : k = i
  · subst k; simp [smul_smul, overlap, mul_assoc]
  · simp [Pi.single_eq_of_ne hk]

theorem path_eq_walkSpace (d : Chart) (w : List (Fin 4)) :
    d.path w = d.walkSpace.pathVec w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    simp only [path, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change d.projection i (d.path w) = _
    rw [ih]
    simp [LengthSeven.AlgebraicWalkSpace.pathVec, List.reverse_append,
      LengthSeven.AlgebraicWalkSpace.prodL_cons_apply, walkSpace, projectionLinear_apply]

theorem reflection_one (d : Chart) : d.reflection octOne = octOne := by
  apply reflection_fixed
  rw [ghost, octDot_smul_right, octOne, octDot_scalar_left, octonionReal_octAssociator]
  ring

theorem reflection_edge (d : Chart) (i : Fin 3) : d.reflection (d.edges i) = d.edges i := by
  apply reflection_fixed
  rw [octDot_comm, ghost, octDot_smul_left]
  fin_cases i <;> simp [octDot_octAssociator_left, octDot_octAssociator_mid,
    octDot_octAssociator_right]

theorem reflection_sub (d : Chart) (x y : Octonion) :
    d.reflection (x - y) = d.reflection x - d.reflection y := by
  simp only [reflection, octDot_sub_left, mul_sub, sub_div, sub_smul]
  abel

theorem reflection_conj (d : Chart) (x : Octonion) :
    d.reflection (octonionConj x) = octonionConj (d.reflection x) := by
  have hr : octonionReal (d.reflection x) = octonionReal x := by
    simp only [reflection, octonionReal_sub, octonionReal_smul, ghost,
      octonionReal_octAssociator, mul_zero, sub_zero]
  rw [octConj_eq_two_real_sub, reflection_sub, reflection_smul, reflection_one,
    octConj_eq_two_real_sub, hr]

private theorem dot_scalar (x : Octonion) (r : ℝ) :
    octDot x (octonionScalar r) = r * octonionReal x := by rw [octDot_comm, octDot_scalar_left]

private theorem dot_assoc_product (x y z : Octonion) :
    octDot (octAssociator x y z) (octonionMul x y) = 0 := by
  rw [octAssociator, octDot_sub_left, octDot_mul_left, octMul_conj_self, dot_scalar,
    octDot_mul_left, octMul_conj_left_cancel, octDot_smul_right,
    octDot_mul_left, octMul_conj_self, dot_scalar, octNormSq_mul]
  ring

theorem reflection_edgeProduct (d : Chart) (i j : Fin 3) :
    d.reflection (octonionMul (d.edges i) (d.edges j)) =
      octonionMul (d.edges i) (d.edges j) := by
  apply reflection_fixed
  rw [octDot_comm, ghost, octDot_smul_left]
  have pair (x y z : Octonion) := dot_assoc_product x y z
  have rev (x y z : Octonion) : octDot (octAssociator x y z) (octonionMul y x) = 0 := by
    rw [octAssociator_swap_12, octDot_neg_left, pair, neg_zero]
  have sq (x y z : Octonion) : octDot (octAssociator x y z) (octonionMul x x) = 0 := by
    have hh : octonionMul x x = (2 * octonionReal x) • x - octonionScalar (octNormSq x) := by
      have h0 := octMul_self_conj x
      rw [octConj_eq_two_real_sub, octonionMul_sub_right, octonionMul_smul_right,
        octonionMul_one_right] at h0
      rw [← h0]; abel
    rw [hh, octDot_sub_right, octDot_smul_right, octDot_octAssociator_left,
      dot_scalar, octonionReal_octAssociator]; ring
  have hrot := octAssociator_cyclic (d.edges 0) (d.edges 1) (d.edges 2)
  have hrot2 := octAssociator_cyclic (d.edges 1) (d.edges 2) (d.edges 0)
  apply mul_eq_zero_of_right
  fin_cases i <;> fin_cases j
  · exact sq (d.edges 0) (d.edges 1) (d.edges 2)
  · exact pair (d.edges 0) (d.edges 1) (d.edges 2)
  · rw [← hrot, ← hrot2]; exact rev (d.edges 2) (d.edges 0) (d.edges 1)
  · exact rev (d.edges 0) (d.edges 1) (d.edges 2)
  · rw [← hrot]; exact sq (d.edges 1) (d.edges 2) (d.edges 0)
  · rw [← hrot]; exact pair (d.edges 1) (d.edges 2) (d.edges 0)
  · rw [← hrot, ← hrot2]; exact pair (d.edges 2) (d.edges 0) (d.edges 1)
  · rw [← hrot]; exact rev (d.edges 1) (d.edges 2) (d.edges 0)
  · rw [← hrot, ← hrot2]; exact sq (d.edges 2) (d.edges 0) (d.edges 1)

def oriented (d : Chart) (i : Fin 3) (reverse : Bool) : Octonion :=
  if reverse then octonionConj (d.edges i) else d.edges i

theorem reflection_oriented (d : Chart) (i : Fin 3) (b : Bool) :
    d.reflection (d.oriented i b) = d.oriented i b := by
  cases b <;> simp [oriented, reflection_conj, reflection_edge]

theorem reflection_orientedProduct (d : Chart) (i j : Fin 3) (a b : Bool) :
    d.reflection (octonionMul (d.oriented i a) (d.oriented j b)) =
      octonionMul (d.oriented i a) (d.oriented j b) := by
  cases a <;> cases b <;>
    simp [oriented, octConj_eq_two_real_sub, octonionMul_sub_left, octonionMul_sub_right,
      octonionMul_smul_left, octonionMul_smul_right, octonionMul_one_left, octonionMul_one_right,
      reflection_sub, reflection_smul, reflection_one, reflection_edge, reflection_edgeProduct]

private theorem reflect_exchange (d : Chart) (h : octNormSq d.ghost ≠ 0)
    (a b : Octonion) (heq : octNormSq a = octNormSq b)
    (hsub : b - a = (-2 : ℝ) • d.ghost) :
    d.reflection a = b := by
  have hb : b = a + (-2 : ℝ) • d.ghost := by rw [← hsub]; abel
  have hnorm := heq
  rw [hb, octNormSq_add, octNormSq_smul, octDot_smul_right] at hnorm
  have hdot : octDot a d.ghost = octNormSq d.ghost := by linarith
  rw [reflection, hdot, mul_div_cancel_right₀ _ h, hb, neg_smul]
  abel

theorem reflection_bracketing (d : Chart) (h : octNormSq d.ghost ≠ 0)
    (i j k : Fin 3)
    (hcyc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1)) :
    d.reflection (octonionMul (d.edges i) (octonionMul (d.edges j) (d.edges k))) =
      octonionMul (octonionMul (d.edges i) (d.edges j)) (d.edges k) := by
  apply reflect_exchange d h
  · simp [octNormSq_mul, mul_assoc]
  · change octAssociator _ _ _ = _
    rcases hcyc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals simp only [ghost, smul_smul]
    · norm_num
    · rw [octAssociator_cyclic (d.edges 0) (d.edges 1) (d.edges 2)]; norm_num
    · rw [octAssociator_cyclic (d.edges 1) (d.edges 2) (d.edges 0),
        octAssociator_cyclic (d.edges 0) (d.edges 1) (d.edges 2)]; norm_num

/-- The octonionic entries before left multiplication and twisting. -/
def raw (d : Chart) : Fin 4 → Fin 4 → Octonion :=
  ![![octOne, octOne, octOne, octOne],
    ![octOne, octonionScalar (d.mass 1), d.oriented 0 false, d.oriented 2 true],
    ![octOne, d.oriented 0 true, octonionScalar (d.mass 2), d.oriented 1 false],
    ![octOne, d.oriented 2 false, d.oriented 1 true, octonionScalar (d.mass 3)]]

theorem raw_conj (d : Chart) (i j : Fin 4) :
    octonionConj (d.raw i j) = d.raw j i := by
  fin_cases i <;> fin_cases j <;>
    simp [raw, oriented, octonionConj_conj, octOne, octonionConj_scalar]

private theorem raw_cases (d : Chart) (i j : Fin 4) :
    (∃ r : ℝ, d.raw i j = r • octOne) ∨
      (∃ k : Fin 3, ∃ b : Bool, d.raw i j = d.oriented k b) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact Or.inl ⟨1, (one_smul ℝ octOne).symm⟩ |
    exact Or.inl ⟨_, octonionScalar_eq_smul _⟩ |
    apply Or.inr; first | exact ⟨0, false, rfl⟩ | exact ⟨0, true, rfl⟩ |
      exact ⟨1, false, rfl⟩ | exact ⟨1, true, rfl⟩ | exact ⟨2, false, rfl⟩ |
      exact ⟨2, true, rfl⟩

theorem reflection_raw (d : Chart) (i j : Fin 4) :
    d.reflection (d.raw i j) = d.raw i j := by
  rcases raw_cases d i j with ⟨r,h⟩ | ⟨k,b,h⟩
  · rw [h, reflection_smul, reflection_one]
  · rw [h, reflection_oriented]

theorem reflection_rawProduct (d : Chart) (i j k l : Fin 4) :
    d.reflection (octonionMul (d.raw i j) (d.raw k l)) = octonionMul (d.raw i j) (d.raw k l) := by
  rcases raw_cases d i j with ⟨r,h⟩ | ⟨a,b,h⟩
  · rw [h, octonionMul_smul_left, octonionMul_one_left, reflection_smul, reflection_raw]
  rcases raw_cases d k l with ⟨r,h'⟩ | ⟨a',b',h'⟩
  · rw [h', octonionMul_smul_right, octonionMul_one_right, reflection_smul, reflection_raw]
  · rw [h, h', reflection_orientedProduct]

private theorem transition_of_fixed (d : Chart) (i j : Fin 4) (x : Octonion)
    (hx : d.reflection x = x)
    (hx' : d.reflection (octonionMul (d.raw i j) x) = octonionMul (d.raw i j) x) :
    d.transition i j x = octonionMul (d.raw i j) x := by
  fin_cases i <;> fin_cases j <;>
    simp [transition, raw, oriented, hx, octonionMul_one_left, octonionMul_scalar_left] at hx' ⊢ <;>
    assumption

theorem transition_one (d : Chart) (i j : Fin 4) :
    d.transition i j octOne = d.raw i j := by
  rw [transition_of_fixed _ _ _ _ (reflection_one d), octonionMul_one_right]
  simpa only [octonionMul_one_right] using d.reflection_raw i j

theorem transition_raw (d : Chart) (i j k l : Fin 4) :
    d.transition i j (d.raw k l) = octonionMul (d.raw i j) (d.raw k l) :=
  transition_of_fixed d i j _ (d.reflection_raw k l) (d.reflection_rawProduct i j k l)

@[simp] theorem transition_anchor_left (d : Chart) (i : Fin 4) (x : Octonion) :
    d.transition 0 i x = x := by fin_cases i <;> rfl

@[simp] theorem transition_anchor_right (d : Chart) (i : Fin 4) (x : Octonion) :
    d.transition i 0 x = x := by fin_cases i <;> rfl

@[simp] theorem mass_anchor (d : Chart) : d.mass 0 = 1 := rfl

private theorem reversed_product (d : Chart) (x y z : Fin 4) :
    octonionMul (d.raw x y) (d.raw y z) + octonionMul (d.raw z y) (d.raw y x) =
      (2 * octonionReal (octonionMul (d.raw x y) (d.raw y z))) • octOne := by
  have hc := octConj_eq_two_real_sub (octonionMul (d.raw x y) (d.raw y z))
  rw [octonionConj_mul, raw_conj, raw_conj] at hc
  rw [hc]; abel

def turn (d : Chart) (x y z : Fin 4) : ℝ :=
  ((d.mass x)⁻¹ * (d.mass y)⁻¹ * (d.mass z)⁻¹) *
    octonionReal (octonionMul (d.raw x y) (d.raw y z))

private theorem single_add' (i : Fin 4) (a b : Octonion) :
    (Pi.single i a : Frames) + Pi.single i b = Pi.single i (a+b) := by
  ext j; by_cases h : j=i <;> simp [h, Pi.single_eq_of_ne]

private theorem single_smul' (i : Fin 4) (r : ℝ) (a : Octonion) :
    r • (Pi.single i a : Frames) = Pi.single i (r • a) := by
  ext j; by_cases h : j=i <;> simp [h, Pi.single_eq_of_ne]

@[simp] theorem raw_anchor (d : Chart) (i : Fin 4) : d.raw i 0 = octOne := by fin_cases i <;> rfl

private theorem corner_path (d : Chart) (x y z : Fin 4) :
    d.projection 0 (d.projection x (d.projection y (d.projection z (Pi.single 0 octOne)))) =
      Pi.single 0 (((d.mass x)⁻¹ * (d.mass y)⁻¹ * (d.mass z)⁻¹) •
        octonionMul (d.raw x y) (d.raw y z)) := by
  simp [projection_single, transition_smul, transition_raw, transition_one, smul_smul,
    mul_assoc]

/-- The symmetrized four-letter corner (R3) at the initial vector. -/
theorem anchor_four_corner (d : Chart) (x y z : Fin 4) :
    d.projection 0 (d.projection x (d.projection y (d.projection z (Pi.single 0 octOne)))) +
      d.projection 0 (d.projection z (d.projection y (d.projection x (Pi.single 0 octOne)))) =
      (2 * d.turn x y z) • (Pi.single 0 octOne : Frames) := by
  rw [corner_path, corner_path, single_add', single_smul']
  have he : (d.mass z)⁻¹ * (d.mass y)⁻¹ * (d.mass x)⁻¹ =
      (d.mass x)⁻¹ * (d.mass y)⁻¹ * (d.mass z)⁻¹ := by ring
  rw [he, ← smul_add, reversed_product, smul_smul, turn]
  congr 2
  ring

private theorem palindrome (x y : Octonion) :
    octonionMul x (octonionMul y x) =
      (2 * octonionReal (octonionMul y x)) • x -
        octNormSq x • octonionConj y := by
  have hc := octConj_eq_two_real_sub (octonionMul y x)
  rw [octonionConj_mul] at hc
  have he : octonionMul y x = (2 * octonionReal (octonionMul y x)) • octOne -
      octonionMul (octonionConj x) (octonionConj y) := by rw [hc]; abel
  conv_lhs => rw [he]
  rw [octonionMul_sub_right, octonionMul_smul_right, octonionMul_one_right,
    octMul_left_conj_cancel]

private theorem cycle_real (a b c : Octonion) :
    octonionReal (octonionMul (octonionMul b c) a) =
      octonionReal (octonionMul (octonionMul a b) c) := by
  rw [octonionReal_mul_comm, ← octonionReal_mul_associative]

private theorem sum_conj (x : Octonion) :
    x + octonionConj x = (2 * octonionReal x) • octOne := by
  rw [octConj_eq_two_real_sub]; abel

private def cycleF (d : Chart) (a b c v : Octonion) :=
  octonionMul a (d.reflection (octonionMul b (d.reflection (octonionMul c (d.reflection v)))))

private def cycleR (d : Chart) (a b c v : Octonion) :=
  d.reflection (octonionMul (octonionConj c) (d.reflection (octonionMul (octonionConj b)
    (d.reflection (octonionMul (octonionConj a) v)))))

private theorem cycle_one (d : Chart) (h : octNormSq d.ghost ≠ 0) (i j k : Fin 3)
    (hcyc : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1)) :
    cycleF d (d.edges i) (d.edges j) (d.edges k) octOne +
      cycleR d (d.edges i) (d.edges j) (d.edges k) octOne =
        (2 * octonionReal (octonionMul (octonionMul (d.edges i) (d.edges j)) (d.edges k))) • octOne := by
  have hpair (u v : Fin 3) : d.reflection (octonionMul (octonionConj (d.edges u))
      (octonionConj (d.edges v))) = _ := d.reflection_orientedProduct u v true true
  simp only [cycleF, cycleR, reflection_one, octonionMul_one_right, reflection_edge,
    reflection_conj, reflection_edgeProduct, hpair]
  simp only [oriented, ite_true] at *
  rw [← octonionConj_mul, ← octonionConj_mul, reflection_conj]
  have hback := d.reflection_involutive h
    (octonionMul (d.edges i) (octonionMul (d.edges j) (d.edges k)))
  rw [d.reflection_bracketing h i j k hcyc] at hback
  rw [hback, sum_conj, ← octonionReal_mul_associative]

private theorem scalar_to_one (r : ℝ) : octonionScalar r = r • octOne := octonionScalar_eq_smul r

private theorem cycle_first (d : Chart) (h : octNormSq d.ghost ≠ 0) (i j k : Fin 3)
    (hcyc : (j = 0 ∧ k = 1 ∧ i = 2) ∨ (j = 1 ∧ k = 2 ∧ i = 0) ∨ (j = 2 ∧ k = 0 ∧ i = 1)) :
    cycleF d (d.edges i) (d.edges j) (d.edges k) (d.edges i) +
      cycleR d (d.edges i) (d.edges j) (d.edges k) (d.edges i) =
        (2 * octonionReal (octonionMul (octonionMul (d.edges i) (d.edges j)) (d.edges k))) • d.edges i := by
  have hp := d.reflection_orientedProduct k j true true
  change d.reflection (octonionMul (octonionConj (d.edges k)) (octonionConj (d.edges j))) = _ at hp
  simp only [oriented, ite_true] at hp
  simp only [cycleF, cycleR, reflection_edge, reflection_edgeProduct, reflection_bracketing _ h j k i hcyc,
    octMul_conj_self (d.edges i), scalar_to_one (octNormSq (d.edges i)), reflection_smul, reflection_one, octonionMul_smul_right,
    octonionMul_one_right, reflection_conj, reflection_edge, hp]
  rw [palindrome, octonionConj_mul, sub_add_cancel, cycle_real]

private theorem cycle_last (d : Chart) (h : octNormSq d.ghost ≠ 0) (i j k : Fin 3)
    (hcyc : (k = 0 ∧ i = 1 ∧ j = 2) ∨ (k = 1 ∧ i = 2 ∧ j = 0) ∨ (k = 2 ∧ i = 0 ∧ j = 1)) :
    cycleF d (d.edges i) (d.edges j) (d.edges k) (octonionConj (d.edges k)) +
      cycleR d (d.edges i) (d.edges j) (d.edges k) (octonionConj (d.edges k)) =
        (2 * octonionReal (octonionMul (octonionMul (d.edges i) (d.edges j)) (d.edges k))) •
          octonionConj (d.edges k) := by
  have hp := d.reflection_orientedProduct i k true true
  simp only [oriented, ite_true] at hp
  have hback := d.reflection_involutive h
    (octonionMul (d.edges k) (octonionMul (d.edges i) (d.edges j)))
  rw [d.reflection_bracketing h k i j hcyc] at hback
  have ht : d.reflection (octonionMul (octonionConj (d.edges j))
      (octonionMul (octonionConj (d.edges i)) (octonionConj (d.edges k)))) =
      octonionMul (octonionMul (octonionConj (d.edges j)) (octonionConj (d.edges i)))
        (octonionConj (d.edges k)) := by
    rw [← octonionConj_mul, ← octonionConj_mul, reflection_conj, hback,
      octonionConj_mul, octonionConj_mul]
  simp only [cycleF, cycleR, reflection_conj, reflection_edge, octMul_self_conj (d.edges k), scalar_to_one (octNormSq (d.edges k)),
    reflection_smul, reflection_one, octonionMul_smul_right, octonionMul_one_right, hp, ht]
  rw [palindrome, reflection_sub, reflection_smul, reflection_smul, reflection_conj,
    reflection_edge, ← octonionConj_mul, octonionConj_conj, reflection_edgeProduct,
    octNormSq_conj, ← octonionConj_mul, octonionReal_conj,
    ← octonionReal_mul_associative]
  abel_nf
  rw [← cycle_real (d.edges i) (d.edges j) (d.edges k),
    ← cycle_real (d.edges j) (d.edges k) (d.edges i)]

def loop (d : Chart) (q v w : Fin 4) (a : Octonion) :=
  d.transition q v (d.transition v w (d.transition w q a))

def tripleReal (d : Chart) (q v w : Fin 4) :=
  octonionReal (octonionMul (octonionMul (d.raw q v) (d.raw v w)) (d.raw w q))

theorem tripleReal_reverse (d : Chart) (q v w : Fin 4) :
    d.tripleReal q w v = d.tripleReal q v w := by
  unfold tripleReal
  conv_lhs => rw [← octonionReal_conj, octonionConj_mul, octonionConj_mul,
    raw_conj, raw_conj, raw_conj, ← octonionReal_mul_associative]

private theorem loop_smul (d : Chart) (q v w : Fin 4) (r : ℝ) (a : Octonion) :
    d.loop q v w (r • a) = r • d.loop q v w a := by simp [loop, transition_smul]

private theorem loop_at_scalar (d : Chart) (q v w : Fin 4) (r : ℝ)
    (h : d.loop q v w octOne + d.loop q w v octOne = (2*d.tripleReal q v w) • octOne) :
    d.loop q v w (octonionScalar r) + d.loop q w v (octonionScalar r) =
      (2*d.tripleReal q v w) • octonionScalar r := by
  rw [scalar_to_one, loop_smul, loop_smul, ← smul_add, h, smul_comm]

private theorem face1 (d : Chart) (h : octNormSq d.ghost ≠ 0) (s : Fin 4) :
    d.loop 1 2 3 (d.raw 1 s) + d.loop 1 3 2 (d.raw 1 s) =
      (2 * d.tripleReal 1 2 3) • d.raw 1 s := by
  have base : d.loop 1 2 3 octOne + d.loop 1 3 2 octOne =
      (2 * d.tripleReal 1 2 3) • octOne := by
    simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_one d h 0 1 2 (by decide)
  fin_cases s
  · exact base
  · exact loop_at_scalar d _ _ _ _ base
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_first d h 0 1 2 (by decide)
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_last d h 0 1 2 (by decide)

private theorem face2 (d : Chart) (h : octNormSq d.ghost ≠ 0) (s : Fin 4) :
    d.loop 2 3 1 (d.raw 2 s) + d.loop 2 1 3 (d.raw 2 s) =
      (2 * d.tripleReal 2 3 1) • d.raw 2 s := by
  have base : d.loop 2 3 1 octOne + d.loop 2 1 3 octOne =
      (2 * d.tripleReal 2 3 1) • octOne := by
    simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_one d h 1 2 0 (by decide)
  fin_cases s
  · exact base
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_last d h 1 2 0 (by decide)
  · exact loop_at_scalar d _ _ _ _ base
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_first d h 1 2 0 (by decide)

private theorem face3 (d : Chart) (h : octNormSq d.ghost ≠ 0) (s : Fin 4) :
    d.loop 3 1 2 (d.raw 3 s) + d.loop 3 2 1 (d.raw 3 s) =
      (2 * d.tripleReal 3 1 2) • d.raw 3 s := by
  have base : d.loop 3 1 2 octOne + d.loop 3 2 1 octOne =
      (2 * d.tripleReal 3 1 2) • octOne := by
    simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_one d h 2 0 1 (by decide)
  fin_cases s
  · exact base
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_first d h 2 0 1 (by decide)
  · simpa [loop, tripleReal, transition, raw, oriented, cycleF, cycleR] using cycle_last d h 2 0 1 (by decide)
  · exact loop_at_scalar d _ _ _ _ base

@[simp] theorem raw_anchor_left (d : Chart) (i : Fin 4) : d.raw 0 i = octOne := by fin_cases i <;> rfl

private theorem face_anchor (d : Chart) (v w s : Fin 4) :
    d.loop 0 v w (d.raw 0 s) + d.loop 0 w v (d.raw 0 s) =
      (2 * d.tripleReal 0 v w) • d.raw 0 s := by
  simp only [loop, tripleReal, raw_anchor, raw_anchor_left,
    transition_anchor_left, transition_one, octonionMul_one_left, octonionMul_one_right]
  rw [← raw_conj d v w, sum_conj]

private theorem face_mid_anchor (d : Chart) (q w s : Fin 4) :
    d.loop q 0 w (d.raw q s) + d.loop q w 0 (d.raw q s) =
      (2 * d.tripleReal q 0 w) • d.raw q s := by
  simp only [loop, tripleReal, raw_anchor, raw_anchor_left, transition_anchor_right,
    transition_anchor_left, transition_raw, octonionMul_one_left]
  rw [← octonionMul_add_left, ← raw_conj d w q, sum_conj,
    octonionMul_smul_left, octonionMul_one_left]

theorem triangle_on_history (d : Chart) (h : octNormSq d.ghost ≠ 0) (q v w s : Fin 4)
    (h₁ : q ≠ v) (h₂ : v ≠ w) (h₃ : q ≠ w) :
    d.loop q v w (d.raw q s) + d.loop q w v (d.raw q s) =
      (2 * d.tripleReal q v w) • d.raw q s := by
  by_cases hq : q=0
  · subst q; exact face_anchor d v w s
  by_cases hv : v=0
  · subst v; exact face_mid_anchor d q w s
  by_cases hw : w=0
  · subst w; rw [add_comm, tripleReal_reverse]; exact face_mid_anchor d q v s
  fin_cases q <;> fin_cases v <;> fin_cases w <;> try contradiction
  all_goals first | exact face1 d h s | exact face2 d h s | exact face3 d h s |
    (rw [add_comm, tripleReal_reverse]; first | exact face1 d h s | exact face2 d h s | exact face3 d h s)

def triangle (d : Chart) (q v w : Fin 4) : ℝ :=
  ((d.mass q)⁻¹ * (d.mass v)⁻¹ * (d.mass w)⁻¹) * d.tripleReal q v w

private theorem projection_triple_single (d : Chart) (q v w : Fin 4) (a : Octonion) :
    d.projection q (d.projection v (d.projection w (Pi.single q a))) =
      Pi.single q (((d.mass q)⁻¹ * (d.mass v)⁻¹ * (d.mass w)⁻¹) • d.loop q v w a) := by
  simp only [projection_single, transition_smul, smul_smul, loop, mul_assoc]

private theorem triangle_scaled_history (d : Chart) (h : octNormSq d.ghost ≠ 0)
    (q v w s : Fin 4) (a : ℝ) (h₁ : q ≠ v) (h₂ : v ≠ w) (h₃ : q ≠ w) :
    let F : Frames := Pi.single q (a • d.raw q s)
    d.projection q (d.projection v (d.projection w F)) +
      d.projection q (d.projection w (d.projection v F)) = (2 * d.triangle q v w) • F := by
  dsimp only
  rw [projection_triple_single, projection_triple_single, single_add', single_smul',
    loop_smul, loop_smul, smul_smul, smul_smul]
  have he : (d.mass q)⁻¹*(d.mass w)⁻¹*(d.mass v)⁻¹*a = (d.mass q)⁻¹*(d.mass v)⁻¹*(d.mass w)⁻¹*a := by ring
  rw [he, ← smul_add, triangle_on_history _ h _ _ _ _ h₁ h₂ h₃, smul_smul, smul_smul, triangle]
  congr 2
  ring

theorem triangle_corner (d : Chart) (h : octNormSq d.ghost ≠ 0)
    (q v w : Fin 4) (t : List (Fin 4)) (ht : t.length ≤ 1)
    (h₁ : q ≠ v) (h₂ : v ≠ w) (h₃ : q ≠ w) :
    let F := d.projection q (d.path t)
    d.projection q (d.projection v (d.projection w F)) +
      d.projection q (d.projection w (d.projection v F)) = (2*d.triangle q v w) • F := by
  dsimp only
  cases t with
  | nil =>
    simpa [path, projection_single, raw_anchor] using
      triangle_scaled_history d h q v w 0 (d.mass q)⁻¹ h₁ h₂ h₃
  | cons s t =>
    cases t with
    | nil =>
      have hh : d.projection q (d.path [s]) =
          Pi.single q (((d.mass q)⁻¹ * (d.mass s)⁻¹) • d.raw q s) := by
        simp [path, projection_single, transition_smul, transition_one, smul_smul]
      rw [hh]
      exact triangle_scaled_history d h q v w s _ h₁ h₂ h₃
    | cons u t => simp at ht

theorem triangle_symm23 (d : Chart) (q v w : Fin 4) :
    d.triangle q v w = d.triangle q w v := by
  unfold triangle
  rw [d.tripleReal_reverse q w v]; ring

private theorem tripleReal_cyclic (d : Chart) (q v w : Fin 4) :
    d.tripleReal v w q = d.tripleReal q v w := cycle_real _ _ _

theorem triangle_symm12 (d : Chart) (q v w : Fin 4) :
    d.triangle q v w = d.triangle v q w := by
  unfold triangle
  rw [d.tripleReal_reverse v w q, d.tripleReal_cyclic q v w]; ring

theorem overlap_symm (d : Chart) (q v : Fin 4) :
    d.overlap q v = d.overlap v q := by
  have hh : d.edgeWeight q v = d.edgeWeight v q := by fin_cases q <;> fin_cases v <;> rfl
  unfold overlap; rw [hh]; ring

def traces (d : Chart) : LengthSeven.TraceData where
  o := d.overlap
  R := d.triangle
  om := ![0, d.turn 2 1 3, d.turn 1 2 3, d.turn 1 3 2]
  o_symm := overlap_symm d
  R_symm12 := triangle_symm12 d
  R_symm23 := triangle_symm23 d

private theorem scalar_norm (r : ℝ) : octNormSq (octonionScalar r) = r^2 := by
  rw [scalar_to_one, octNormSq_smul, octNormSq_one, mul_one]

theorem edgeWeight_norm (d : Chart) (i j : Fin 4) : octNormSq (d.raw i j) = d.edgeWeight i j := by
  fin_cases i <;> fin_cases j <;>
    simp [raw, oriented, edgeWeight, octNormSq_one, scalar_norm, octNormSq_conj]

private theorem dot_mul_self (a b : Octonion) :
    octDot b (octonionMul a b) = octNormSq b * octonionReal a := by
  rw [octDot_comm, octDot_mul_right, octMul_self_conj, dot_scalar]

private theorem path_two (d : Chart) (x y : Fin 4) :
    d.path [x,y] = Pi.single y (((d.mass y)⁻¹ * (d.mass x)⁻¹) • d.raw y x) := by
  simp [path, projection_single, transition_smul, transition_one, smul_smul]

private theorem trace_singleton (d : Chart) (x : Fin 4) :
    d.walkSpace.L [x] = d.overlap 0 x := by
  change d.form (Pi.single 0 octOne) (d.projection x (Pi.single 0 octOne)) = _
  rw [projection_single, form_single, row_single, transition_anchor_left, transition_anchor_right,
    octDot_smul_right, octDot_self, octNormSq_one, mul_one]
  have h : d.edgeWeight 0 x = 1 := by fin_cases x <;> rfl
  simp [overlap, h]

@[simp] theorem walkSpace_P (d : Chart) (i : Fin 4) (F : Frames) :
    d.walkSpace.P i F = d.projection i F := d.projectionLinear_apply i F

@[simp] theorem walkSpace_form (d : Chart) (F G : Frames) : d.walkSpace.form F G = d.form F G := rfl

@[simp] theorem walkSpace_anchor (d : Chart) : d.walkSpace.ξ = Pi.single 0 octOne := rfl

private theorem trace_six (d : Chart) (x y z : Fin 4) :
    d.walkSpace.L [x,y,0,z,y,x] = d.overlap 0 x * d.overlap x y * d.triangle 0 y z := by
  let W := d.walkSpace
  have hx : W.L [x,y,0,z,y,x] = W.form (W.pathVec [x,y])
      (W.P 0 (W.P z (W.pathVec [x,y]))) := by
    change W.form W.ξ (W.prodL [x,y] _) = W.form (W.prodL [y,x] W.ξ) _
    rw [W.adjoint_prodL]; rfl
  rw [hx]
  dsimp only [W]
  simp only [walkSpace_form, walkSpace_P]
  rw [← d.path_eq_walkSpace, path_two, projection_single, projection_single, form_single, row_single]
  simp only [mass_anchor, inv_one, one_smul, transition_anchor_left, transition_anchor_right,
    transition_smul, transition_raw, octDot_smul_left, octDot_smul_right, dot_mul_self, edgeWeight_norm]
  have he : d.edgeWeight 0 x = 1 := by fin_cases x <;> rfl
  have hes : d.edgeWeight y x = d.edgeWeight x y := by fin_cases x <;> fin_cases y <;> rfl
  have hr : octonionReal (d.raw z y) = octonionReal (d.raw y z) := by
    rw [← raw_conj d y z, octonionReal_conj]
  simp only [triangle, tripleReal, raw_anchor_left, raw_anchor, octonionMul_one_left, octonionMul_one_right,
    overlap, mass_anchor, inv_one, he, hes, hr]
  ring

private theorem turn_symm (d : Chart) (x y z : Fin 4) :
    d.turn x y z = d.turn z y x := by
  have he : octonionReal (octonionMul (d.raw z y) (d.raw y x)) =
      octonionReal (octonionMul (d.raw x y) (d.raw y z)) := by
    rw [← octonionReal_conj, octonionConj_mul, raw_conj, raw_conj]
  unfold turn; rw [he]; ring

private theorem omega_of_order (d : Chart) (x y z : Fin 4) (h : LengthSeven.IsOrderingBCD x y z) :
    d.turn x y z = d.traces.om y := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;> try contradiction
  all_goals first | rfl | exact turn_symm d _ _ _

/-- The comparison form of the paper satisfies all the short-history relations. -/
theorem octComparison_hypotheses (d : Chart) (h : octNormSq d.ghost ≠ 0) :
    LengthSeven.AlgebraicWalkHypotheses d.walkSpace d.traces where
  singleton x _ := trace_singleton d x
  six x y z _ := trace_six d x y z
  r1 t q v _ _ := by
    simp only [walkSpace_P, projection_idem, projection_roundTrip _ h, traces]
  r2 t q v w hq hv hw ht := by
    simp only [walkSpace_P, projection_idem, ← path_eq_walkSpace]
    exact d.triangle_corner h q v w t ht hq hv hw
  r3 x y z ho := by
    have hfix := d.walkSpace.fixA
    simp only [walkSpace_P, walkSpace_anchor] at hfix ⊢
    rw [hfix, anchor_four_corner, omega_of_order d _ _ _ ho]

end Chart
end AlbertSequential.OctonionicWalkComparison
