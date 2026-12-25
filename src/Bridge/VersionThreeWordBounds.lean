/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Bridge.C12
public import LengthSeven.EveryState
public import Assembly.UniformSevenMargin

@[expose] public section
noncomputable section

namespace AlbertChallenge.Bridge

universe v

/-- A positive margin, the same for every representation, on some word of length at most seven that
begins with "yes" on test `0`. -/
theorem positive_seven_step_margin_bridge (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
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
  have hNative : 0 < AlbertSequential.fourPointInvariant (fun i => toT (p i)) := by
    rwa [fourPointInvariant_toT]
  obtain ⟨hδ, hHilbert, hQuaternionic⟩ :=
    AlbertSequential.Ends.uniformSevenMargin_physical_witness.{v}
      (fun i => toT (p i)) (atoms_toT hp) hNative
  have word_mem (w : Word 4) (hw : w ∈ AlbertSequential.Ends.reducedSevenAYesWords) :
      w ∈ yesFirstUpTo 7 :=
    ((AlbertSequential.Ends.mem_reducedSevenAYesWords w).1 hw).1
  refine ⟨_, hδ, ?_, ?_, ?_⟩
  · intro H _ _ _ M
    obtain ⟨w, hw, hgap⟩ := hHilbert ℝ H M
    exact ⟨w, word_mem w hw, by rwa [maximallyMixed_toT, wordProbability_toT] at hgap⟩
  · intro H _ _ _ M
    obtain ⟨w, hw, hgap⟩ := hHilbert ℂ H M
    exact ⟨w, word_mem w hw, by rwa [maximallyMixed_toT, wordProbability_toT] at hgap⟩
  · intro H _ _ _ S M
    obtain ⟨w, hw, hgap⟩ := hQuaternionic H S M
    exact ⟨w, word_mem w hw, by rwa [maximallyMixed_toT, wordProbability_toT] at hgap⟩

/-- Seven presses separate from every Albert state, for four atoms with positive invariant, on words
whose first outcome is "yes", while six can match the maximally mixed state. -/
theorem seven_steps_every_state_bridge (p : Fin 4 → Albert) (hp : ∀ i, IsAtom (p i))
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
  have hNative : 0 < AlbertSequential.fourPointInvariant (fun i => toT (p i)) := by
    rwa [fourPointInvariant_toT]
  refine ⟨?_, six_step_model_bridge p hp ((fourPoint_criterion_bridge p hp).2.1 hA)⟩
  intro ρ hρ
  have exclude {A : Type v} [Ring A] [StarRing A] [Module ℝ A] [IsScalarTower ℝ A A]
      [SMulCommClass ℝ A A] [StarModule ℝ A]
      (M : AlbertSequential.AlgebraicProjectiveData (Fin 4) A) (probability : Word 4 → ℝ)
      (hProbability : ∀ w, M.probability w = probability w)
      (hMatch : ∀ w : Word 4, w.length ≤ 7 → w.head?.map Prod.snd = some true →
        probability w = wordProbability p ρ w) : False :=
    AlbertSequential.BlockB.everystate_lengthSeven_algebraic
      (fun i => toT (p i)) (atoms_toT hp) hNative (toT ρ) ((isDensity_toT ρ).2 hρ) M
      (fun w hLength hHead => by rw [hProbability, hMatch w hLength hHead, wordProbability_toT])
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ _ M hMatch
    exact exclude (ofProjectiveRepresentation M) M.probability
      (ofProjectiveRepresentation_probability M) hMatch
  · intro H _ _ _ M hMatch
    exact exclude (ofProjectiveRepresentation M) M.probability
      (ofProjectiveRepresentation_probability M) hMatch
  · intro H _ _ _ S M hMatch
    exact exclude (ofQuaternionicRepresentation M) M.probability
      (ofQuaternionicRepresentation_probability M) hMatch

end AlbertChallenge.Bridge
