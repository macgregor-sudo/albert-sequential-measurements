/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Uniform.Main
public import LengthSeven.AlgebraicWalkSpace
public import LengthSeven.NegativeVectors.Conclusion

@[expose] public section
noncomputable section

namespace AlbertSequential.LengthSeven.TableModel

open LemmaB

/-- The three parameters μ of the blocks B, C, D, in this order. -/
def roomMu (p : Params ℝ) : Fin 3 → ℝ := ![p.μB, p.μC, p.μD]

private theorem normalized_entries (p : Params ℝ) (hB : 0 < p.μB) (hC : 0 < p.μC)
    (hD : 0 < p.μD) :
    (∀ i, (2 * αv p i)⁻¹ * ((2 * αv p i)⁻¹ * gramXi p i i) =
      p.Dhat * (1 + (roomMu p i)^2 / p.μ)) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (2 * αv p i)⁻¹ * ((2 * αv p j)⁻¹ * gramXi p i j) =
        -p.Dhat * (1 + 1 / roomMu p k)) := by
  have hBm : p.mB = p.μB + 1 := by simp [Params.μB]
  have hCm : p.mC = p.μC + 1 := by simp [Params.μC]
  have hDm : p.mD = p.μD + 1 := by simp [Params.μD]
  constructor
  · intro i
    fin_cases i <;> simp [αv, gramXi, roomMu, Params.αB, Params.αC, Params.αD, Params.μ]
      <;> field_simp [hB.ne', hC.ne', hD.ne'] <;> ring
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> try contradiction
    all_goals simp [αv, gramXi, roomMu, Params.αB, Params.αC, Params.αD, Params.μ, hBm,hCm,hDm]
    all_goals field_simp [hB.ne', hC.ne', hD.ne']; ring

/-- Transfer the three normalized vectors to a walk space with the given Gram entries of the
28 words. -/
theorem negativeGram_of_pathGram {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : AlgebraicWalkSpace V) (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i))
    (hA : 0 < fourPointInvariant q)
    (hgram : ∀ i j : Fin 28, W.form (W.pathVec (word28 i)) (W.pathVec (word28 j)) =
      Q (toTraces (nativeTraceData q)).toParams (uhat (toTraces (nativeTraceData q)).toParams (word28 i)) (uhat (toTraces (nativeTraceData q)).toParams (word28 j))) :
    let p := (toTraces (nativeTraceData q)).toParams
    ∃ X : Fin 3 → V,
      (∀ i, X i ∈ Submodule.span ℝ (Set.range (fun k : Fin 28 => W.pathVec (word28 k)))) ∧
      (∀ i, W.form (X i) (X i) = p.Dhat * (1 + (roomMu p i)^2 / p.μ)) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        W.form (X i) (X j) = -p.Dhat * (1 + 1 / roomMu p k)) ∧
      (Matrix.of fun i j => W.form (X i) (X j)).det =
        -4 * p.Dhat^3 / ((1-fpOverlap q 0 1)*(1-fpOverlap q 0 2)*(1-fpOverlap q 0 3)) ∧
      (Matrix.of fun i j => W.form (X i) (X j)).det < 0 := by
  let τ := toTraces (nativeTraceData q)
  let p := τ.toParams
  have oB := overlap_bounds_of_fourPoint_pos q hq hA 0 1 (by decide)
  have oC := overlap_bounds_of_fourPoint_pos q hq hA 0 2 (by decide)
  have oD := overlap_bounds_of_fourPoint_pos q hq hA 0 3 (by decide)
  have invGt (a : ℝ) (h : 0 < a ∧ a < 1) : 1 < a⁻¹ := by
    rw [lt_inv_comm₀ one_pos h.1, inv_one]; exact h.2
  have mB : 1 < p.mB := invGt _ oB
  have mC : 1 < p.mC := invGt _ oC
  have mD : 1 < p.mD := invGt _ oD
  have μB : 0 < p.μB := sub_pos.mpr mB
  have μC : 0 < p.μC := sub_pos.mpr mC
  have μD : 0 < p.μD := sub_pos.mpr mD
  have tr := Uniform.native_traceRelation q hq
  have ht : p.tau = 0 := Traces.tau_eq_zero τ oB.1.ne' oC.1.ne' oD.1.ne' tr
  obtain ⟨c, hc, _, _⟩ := lemmaB_model p ht ⟨by linarith, by linarith, by linarith⟩
  let raw (i : Fin 3) := ∑ k, c i k • W.pathVec (word28 k)
  let X (i : Fin 3) := (2 * αv p i)⁻¹ • raw i
  have hg (i j : Fin 3) : W.form (raw i) (raw j) = Q p (Xi p i) (Xi p j) := by
    apply transport_gram p W.form _ _ c hc
    simpa only [word28_bridge] using hgram
  have hn (i j : Fin 3) : W.form (X i) (X j) =
      Q p ((2 * αv p i)⁻¹ • Xi p i) ((2 * αv p j)⁻¹ • Xi p j) := by
    simp only [X, map_smul, LinearMap.smul_apply, smul_eq_mul, hg, Q_smul_left, Q_smul_right]
  have he (i j : Fin 3) : W.form (X i) (X j) =
      (2 * αv p i)⁻¹ * ((2 * αv p j)⁻¹ * gramXi p i j) := by
    rw [hn, Q_smul_left, Q_smul_right, gram_Xi p ht]
  have hd : (Matrix.of fun i j => W.form (X i) (X j)).det =
      -4 * p.Dhat^3 / ((1-fpOverlap q 0 1)*(1-fpOverlap q 0 2)*(1-fpOverlap q 0 3)) := by
    simp_rw [hn]
    exact Traces.det_gram_normalised_traces τ tr oB.1.ne' oC.1.ne' oD.1.ne'
      oB.2.ne oC.2.ne oD.2.ne
  have hΔ : 0 < p.Dhat := by
    change 0 < τ.toParams.Dhat
    rw [Traces.Dhat_toParams τ oB.1.ne' oC.1.ne' oD.1.ne', Uniform.native_Acal]
    change 0 < (p.mB * p.mC * p.mD)^3 * fourPointInvariant q
    exact mul_pos (pow_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) _) hA
  obtain ⟨d, off⟩ := normalized_entries p μB μC μD
  refine ⟨X, ?_, fun i => (he i i).trans (d i), fun i j k hij hik hjk =>
    (he i j).trans (off i j k hij hik hjk), hd, ?_⟩
  · intro i
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro k _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩)
  · rw [hd]
    exact div_neg_of_neg_of_pos (by nlinarith [pow_pos hΔ 3])
      (mul_pos (mul_pos (sub_pos.mpr oB.2) (sub_pos.mpr oC.2)) (sub_pos.mpr oD.2))

end AlbertSequential.LengthSeven.TableModel
