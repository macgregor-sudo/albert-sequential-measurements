/- SPDX-License-Identifier: Apache-2.0 -/
module

public import LengthSeven.WalkReductionComplete

/-! The three vector identities for short histories imply the two scalar identities
used in the reduction of walks. The form is symmetric and can be indefinite. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace AlbertSequential.LengthSeven

open AlgebraicWalkSpace

/-- The three short-history vector relations for four labelled projections. -/
structure ShortHistoryRelations {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : AlgebraicWalkSpace V) (τ : TraceData) : Prop where
  r1 : ∀ (t : List Letter) (q v : Letter), q ≠ v → t.length ≤ 2 →
    let η := W.P q (W.pathVec t)
    W.P q (W.P v (W.P q η)) = τ.o q v • η
  r2 : ∀ (t : List Letter) (q v w : Letter), q ≠ v → v ≠ w → q ≠ w → t.length ≤ 1 →
    let η := W.P q (W.pathVec t)
    W.P q (W.P v (W.P w (W.P q η))) + W.P q (W.P w (W.P v (W.P q η))) =
      (2 * τ.R q v w) • η
  r3 : ∀ x y z : Letter, IsOrderingBCD x y z →
    W.P 0 (W.P x (W.P y (W.P z (W.P 0 W.ξ)))) +
      W.P 0 (W.P z (W.P y (W.P x (W.P 0 W.ξ)))) = (2 * τ.om y) • W.ξ

/-- In a walk space, the value of a one-letter walk follows by compressing at the initial letter.
For the six-letter identity, the two histories in the second vector relation are reverses. -/
theorem ShortHistoryRelations.toWalkHypotheses {V : Type*} [AddCommGroup V] [Module ℝ V]
    {W : AlgebraicWalkSpace V} {τ : TraceData} (h : ShortHistoryRelations W τ) :
    AlgebraicWalkHypotheses W τ := by
  have singleton (x : Letter) (hx : x ≠ 0) : W.L [x] = τ.o 0 x := by
    have h0 := h.r1 [] 0 x hx.symm (by decide)
    simp only [pathVec, List.reverse_nil, prodL_nil_apply, W.fixA] at h0
    calc
      W.L [x] = W.form (W.P 0 W.ξ) (W.P x W.ξ) := by simp [L, W.fixA]
      _ = W.form W.ξ (W.P 0 (W.P x W.ξ)) := W.selfAdj 0 _ _
      _ = τ.o 0 x := by rw [h0]; simp [W.unit]
  refine { singleton := singleton, r1 := h.r1, r2 := h.r2, r3 := h.r3, six := ?_ }
  intro x y z hxyz
  obtain ⟨hx, hy, hz, hxy, hyz, _⟩ := hxyz
  have hxyx : W.L [x, y, x] = τ.o x y * W.L [x] := by
    have rule := h.r1 [] x y hxy (by decide)
    simp only [pathVec, List.reverse_nil, prodL_nil_apply, W.idem] at rule
    have scalar := congrArg (fun u => W.form W.ξ u) rule
    simpa only [L, prodL_cons_apply, prodL_nil_apply, map_smul, smul_eq_mul] using scalar
  have rule := h.r2 [x] y 0 z hy hz.symm hyz (by simp)
  simp only [pathVec, List.reverse_cons, List.reverse_nil, List.nil_append,
    prodL_cons_apply, prodL_nil_apply, W.idem] at rule
  have pair := congrArg (fun u => W.form (W.P x W.ξ) u) rule
  simp only [map_add, map_smul, smul_eq_mul, W.selfAdj] at pair
  change W.L [x,y,0,z,y,x] + W.L [x,y,z,0,y,x] = (2 * τ.R y 0 z) * W.L [x,y,x] at pair
  have reversed : W.L [x,y,z,0,y,x] = W.L [x,y,0,z,y,x] := W.L_reverse [x,y,0,z,y,x]
  rw [reversed, hxyx, singleton x hx, τ.R_symm12 y 0 z] at pair
  linarith only [pair]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : AlgebraicWalkSpace V} {τ : TraceData}

/-- The polynomial for a walk through eight letters depends only on the thirteen traces. -/
theorem ShortHistoryRelations.walkValue (h : ShortHistoryRelations W τ)
    (w : List Letter) (hw : w.length ≤ 8) :
    W.L w = MvPolynomial.eval₂ (Int.castRingHom ℝ) (walkTraceCoordinates τ) (walkUpsilon w) :=
  algebraicWalk_L_eq_upsilon W τ h.toWalkHypotheses w hw

/-- The same polynomial gives the Gram entry of two histories through four letters. -/
theorem ShortHistoryRelations.historyGram (h : ShortHistoryRelations W τ)
    (u v : List Letter) (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    W.form (W.pathVec u) (W.pathVec v) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (walkTraceCoordinates τ) (walkUpsilon (u ++ v.reverse)) :=
  algebraicWalk_gram_eq_upsilon W τ h.toWalkHypotheses u v hu hv

end AlbertSequential.LengthSeven
