/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CyclicWordVectors

/-! Vanishing finite combinations of effects on prescribed histories. -/
@[expose] public section
noncomputable section
namespace AlbertSequential
variable {ι A J : Type*} [Ring A] [StarRing A] [Module ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [StarModule ℝ A]
  [AddCommGroup J] [Module ℝ J]
local instance : Algebra ℝ A := Algebra.ofModule smul_mul_assoc mul_smul_comm

private def historyEffectUpdate (U : Outcome ι → Module.End ℝ J) :
    Word ι → Module.End ℝ J
  | [] => LinearMap.id
  | a :: t => (U a).comp (historyEffectUpdate U t)

private theorem effect_append (θ : Word ι → J) (U : Outcome ι → Module.End ℝ J)
    (hθ : ∀ a w, θ (a :: w) = U a (θ w)) (t w : Word ι) :
    θ (t ++ w) = historyEffectUpdate U t (θ w) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change θ (a :: (t ++ w)) = U a (historyEffectUpdate U t (θ w))
    rw [hθ, ih]

/-- A self-adjoint operator whose square has a vanishing finite word lift
annihilates every history on which the supported word probabilities match. -/
theorem cyclic_null_on_histories_of_effect_recursion (M : AlgebraicProjectiveData ι A)
    (θ : Word ι → J) (U : Outcome ι → Module.End ℝ J)
    (hθ : ∀ a w, θ (a :: w) = U a (θ w)) (ω : J →ₗ[ℝ] ℝ)
    (c : Word ι →₀ ℝ) (Z : CyclicWordAlgebra M)
    (hself : star (Z : A) = Z)
    (hE : c.sum (fun w a => a • wordOperator M.projection w) = (Z : A) * Z)
    (hzero : c.sum (fun w a => a • θ w) = 0) (T : Set (Word ι))
    (hmatch : ∀ t ∈ T, ∀ w ∈ c.support, M.probability (t ++ w) = ω (θ (t ++ w)))
    (t : Word ι) (ht : t ∈ T) :
    cyclicHilbertRepresentation M Z
      (wordAmplitude (cyclicHilbertProjection M) t (cyclicHilbertVector M)) = 0 := by
  classical
  let B := wordAmplitude M.projection t
  have hn : M.state (star B * ((Z : A) * Z) * B) = 0 := by
    rw [← hE, Finsupp.sum, Finset.mul_sum, Finset.sum_mul, map_sum]
    calc
      _ = ∑ w ∈ c.support, c w * M.probability (t ++ w) := by
        apply Finset.sum_congr rfl
        intro w _
        simp only [B, AlgebraicProjectiveData.probability, wordOperator_append, mul_smul_comm,
          smul_mul_assoc, map_smul, smul_eq_mul]
      _ = ∑ w ∈ c.support, c w * ω (θ (t ++ w)) := by
        exact Finset.sum_congr rfl (fun w hw => congrArg (c w * ·) (hmatch t ht w hw))
      _ = (ω.comp (historyEffectUpdate U t)) (c.sum (fun w a => a • θ w)) := by
        rw [Finsupp.sum, map_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [map_smul, LinearMap.comp_apply, ← effect_append θ U hθ, smul_eq_mul]
      _ = 0 := by rw [hzero, map_zero]
  rw [← cyclicHilbertRepresentation_word]
  change cyclicHilbertRepresentation M Z
    (cyclicHilbertRepresentation M (cyclicWordElement M t) (cyclicHilbertVector M)) = 0
  rw [← mul_apply_eq_comp, ← map_mul, cyclicHilbertAction_vector]
  apply norm_eq_zero.mp
  have hsq := cyclicPreHilbert_norm_sq M (cyclicWordAlgebraEquiv M (Z * cyclicWordElement M t))
  change ‖_‖ ^ 2 = M.state (star ((Z : A) * B) * ((Z : A) * B)) at hsq
  rw [star_mul, hself] at hsq
  rw [mul_assoc, mul_assoc] at hn
  simp only [mul_assoc] at hsq
  rw [hn] at hsq
  rw [UniformSpace.Completion.norm_coe]
  exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hsq

/-- With all words matched, the cyclic representation of the lifted
operator vanishes on the closure of the span of all histories. -/
theorem cyclic_null_operator_of_effect_recursion (M : AlgebraicProjectiveData ι A)
    (θ : Word ι → J) (U : Outcome ι → Module.End ℝ J)
    (hθ : ∀ a w, θ (a :: w) = U a (θ w)) (ω : J →ₗ[ℝ] ℝ)
    (c : Word ι →₀ ℝ) (Z : CyclicWordAlgebra M)
    (hself : star (Z : A) = Z)
    (hE : c.sum (fun w a => a • wordOperator M.projection w) = (Z : A) * Z)
    (hzero : c.sum (fun w a => a • θ w) = 0)
    (hmatch : ∀ w, M.probability w = ω (θ w)) :
    cyclicHilbertRepresentation M Z = 0 := by
  let F := cyclicHilbertRepresentation M Z
  have hk : Dense (LinearMap.ker F.toLinearMap : Set (CyclicHilbert M)) := by
    apply (cyclicHilbert_cyclic M).mono
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact cyclic_null_on_histories_of_effect_recursion M θ U hθ ω c Z hself hE hzero Set.univ
      (fun t _ w _ => hmatch (t ++ w)) t (Set.mem_univ t)
  have hall := hk.closure_eq
  rw [F.isClosed_ker.closure_eq] at hall
  ext x
  exact (Set.eq_univ_iff_forall.mp hall) x

end AlbertSequential
