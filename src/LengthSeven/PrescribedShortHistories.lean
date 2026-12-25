/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LengthSeven.ShortRules

/-! The precise seventeen purity instances used for the short-history
quadruple relation. -/

@[expose] public section
noncomputable section
namespace AlbertSequential.LengthSeven
open AlbertSequential

/-- The words whose probabilities imply (R3_0) in Lemma 5.4, for its seventeen suffixes. Repeated
entries within the lists have no effect on coverage. -/
def r3PrescribedWords (x y z : Letter) : List (Word Letter) :=
  r2Words [] 0 z y ++ r2Words [] 0 x y ++
    (p3PurityWords x y z ++ p3PurityWords z x y ++ p3PurityWords y x z)

theorem r3PrescribedWords_length (x y z : Letter) :
    ∀ u ∈ r3PrescribedWords x y z, (dropYesA u).length ≤ 6 := by
  simp [r3PrescribedWords, p3PurityWords, r2Words, purityWords, purityMirror, dropYesA]

namespace WalkForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : WalkForm V}
  {τ : TraceData} {S : Set (Word Letter)} {f : Word Letter → ℝ}

private theorem paired_p3_signed (hrep : W.Reproduces S f) (hT : TableValues τ f)
    (x y z : Letter) (ho : IsOrderingBCD x y z)
    (hS : Covers S (p3PurityWords x y z)) (v : V) :
    W.form (W.vec [(z, true), (0, true)]) v -
      (W.form (W.vec [(y, true), (z, true), (0, true)]) v +
        W.form (W.vec [(z, true), (y, true), (0, true)]) v) -
      (W.form (W.vec [(x, true), (z, true), (0, true)]) v +
        W.form (W.vec [(z, true), (x, true), (0, true)]) v) +
      W.form (W.piC x y z []) v + W.form (W.piC x z y []) v =
    τ.p3Const x y z * W.form (W.vec []) v := by
  have pur (a b : Bool)
      (hc : Covers S (purityWords [] (0, true) [(x, a), (y, b), (z, true)])) :
      W.form (W.vec [(x, a), (y, b), (z, true), (y, b), (x, a), (0, true)]) v =
        τ.c3 a b x y z * W.form (W.vec []) v := by
    have h := (W.purityHolds_iff _ _ _ _).mp (p3Purity_of_table hrep hT x y z ho a b hc)
    have hbase : W.vec ([] ++ [(0, true)]) = W.ξ := by
      simp [vec, seqL_cons_apply, W.fixA]
    rw [hbase] at h
    simpa [purityMirror, vec] using h v
  unfold p3PurityWords at hS
  have hFF := pur false false hS.left.left.left
  have hFT := pur false true hS.left.left.right
  have hTF := pur true false hS.left.right
  have hTT := pur true true hS.right
  have key := congrArg (fun w => W.form w v) (W.p3_identity x y z W.ξ)
  change W.form (W.vec _ - W.vec _ - W.vec _ + W.vec _) v =
    W.form (W.vec _ - (W.vec _ + W.vec _) - (W.vec _ + W.vec _) +
      W.piC x y z [] + W.piC x z y []) v at key
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at key
  linear_combination -key + hFF - hFT - hTF + hTT +
    τ.c3_signed_sum x y z * W.form (W.vec []) v

/-- Matching on the prescribed words suffices for the quadruple rule at
the base test. -/
theorem r3_of_prescribed_words (hrep : W.Reproduces S f) (hT : TableValues τ f)
    (x y z : Letter) (ho : IsOrderingBCD x y z)
    (hS : Covers S (r3PrescribedWords x y z)) : W.R3Holds τ x y z := by
  unfold r3PrescribedWords at hS
  have zxy : IsOrderingBCD z x y := by
    rcases ordering_cases x y z ho with h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> decide
  have yxz : IsOrderingBCD y x z := by
    rcases ordering_cases x y z ho with h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> decide
  have hz := r2_of_table hrep hT [] 0 z y hS.left.left
  have hx := r2_of_table hrep hT [] 0 x y hS.left.right
  have hy := r1_of_table hrep hT [] 0 y hS.left.left.left.left
  intro r
  rw [W.piC_append x y z r, show W.vec r = W.seqL r (W.vec []) from rfl, ← map_smul]
  apply W.eqv_of_base
  intro v
  have hA := paired_p3_signed hrep hT x y z ho hS.right.left.left v
  have hB := paired_p3_signed hrep hT z x y zxy hS.right.left.right v
  have hC := paired_p3_signed hrep hT y x z yxz hS.right.right v
  have kZ := hz [] v
  have kX := hx [] v
  have kY := hy [] v
  simp only [List.nil_append, List.append_nil, vec_cons_yesA, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at kZ kX kY
  simp only [TraceData.p3Const, TraceData.dpair] at hA hB hC
  rw [τ.R_symm23 0 y z] at hA
  rw [τ.R_symm23 0 y z] at hC
  simp only [piC, List.append_nil, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul] at hA hB hC ⊢
  linear_combination (hA + hB - hC - kY + kZ + kX) / 2

end WalkForm
end AlbertSequential.LengthSeven
