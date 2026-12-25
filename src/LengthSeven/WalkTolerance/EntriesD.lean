/- SPDX-License-Identifier: Apache-2.0
   Error propagation for the reduction rules on histories. -/
module

public import LengthSeven.WalkTolerance.Chains

set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedVariables false
@[expose] public section
noncomputable section
namespace AlbertSequential.LengthSeven.LemmaA.WalkTolerance

open AlbertSequential AlbertSequential.LengthSeven.LemmaA
open WalkForm ShortTableInput

set_option hygiene false in
/-- Evaluate a Gram-entry polynomial and sort the arguments of the symbols `o`, `R`, `ω`. -/
local macro "gram_nf" : tactic =>
  `(tactic| (simp only [TracePoly.eval, monoEval, traceVars,
    τ.o_symm 1 0,
    τ.o_symm 2 0,
    τ.o_symm 3 0,
    τ.o_symm 2 1,
    τ.o_symm 3 1,
    τ.o_symm 3 2,
    R_213 τ 0 1 2,
    R_132 τ 0 1 2,
    R_231 τ 0 1 2,
    R_312 τ 0 1 2,
    R_321 τ 0 1 2,
    R_213 τ 0 1 3,
    R_132 τ 0 1 3,
    R_231 τ 0 1 3,
    R_312 τ 0 1 3,
    R_321 τ 0 1 3,
    R_213 τ 0 2 3,
    R_132 τ 0 2 3,
    R_231 τ 0 2 3,
    R_312 τ 0 2 3,
    R_321 τ 0 2 3,
    R_213 τ 1 2 3,
    R_132 τ 1 2 3,
    R_231 τ 1 2 3,
    R_312 τ 1 2 3,
    R_321 τ 1 2 3]; (try push_cast); ring))

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {W : WalkForm V} {τ : TraceData} {ε : ℝ}

theorem gram_21_21 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 21))) (gram28 τ 21 21) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3]) (by decide),
    show gram28 τ 21 21 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W02 h 3 1 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 3 1 2 1)).transport rfl rfl
  gram_nf

theorem gram_21_22 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 22))) (gram28 τ 21 22) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3]) (by decide),
    show gram28 τ 21 22 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W03 h 1 3 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 3 2 2)).transport rfl rfl
  gram_nf

theorem gram_21_23 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 23))) (gram28 τ 21 23) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3]) (by decide),
    show gram28 τ 21 23 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  apply ((walk_W03 h 2 3 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 3 1 2)).transport rfl rfl
  gram_nf

theorem gram_21_24 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 24))) (gram28 τ 21 24) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 0, 2, 1]) (by decide),
    show gram28 τ 21 24 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W08 h 3 2 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 3 2 1 16)).transport rfl rfl
  gram_nf

theorem gram_21_25 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 25))) (gram28 τ 21 25) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3]) (by decide),
    show gram28 τ 21 25 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  apply ((walk_W05 h 2 1 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 1 3 4)).transport rfl rfl
  gram_nf

theorem gram_21_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 26))) (gram28 τ 21 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3]) (by decide),
    show gram28 τ 21 26 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  apply ((walk_W05 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 4)).transport rfl rfl
  gram_nf

theorem gram_21_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 21)) (W.pathVec (word28 27))) (gram28 τ 21 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 3]) (by decide),
    show gram28 τ 21 27 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  apply ((walk_W10 h 3 1 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 3 1 2 5)).transport rfl rfl
  gram_nf

theorem gram_22_22 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 22))) (gram28 τ 22 22) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1]) (by decide),
    show gram28 τ 22 22 = TracePoly.eval τ [(1, [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W04 h 1 3 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 3 2 3)).transport rfl rfl
  gram_nf

theorem gram_22_23 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 23))) (gram28 τ 22 23) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2]) (by decide),
    show gram28 τ 22 23 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  apply ((walk_W05 h 1 3 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 3 2 4)).transport rfl rfl
  gram_nf

theorem gram_22_24 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 24))) (gram28 τ 22 24) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1]) (by decide),
    show gram28 τ 22 24 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  apply ((walk_W18 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 24)).transport rfl rfl
  gram_nf

theorem gram_22_25 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 25))) (gram28 τ 22 25) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2]) (by decide),
    show gram28 τ 22 25 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W09 h 1 3 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 3 2 20)).transport rfl rfl
  gram_nf

theorem gram_22_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 26))) (gram28 τ 22 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1]) (by decide),
    show gram28 τ 22 26 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  apply ((walk_W10 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 5)).transport rfl rfl
  gram_nf

theorem gram_22_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 22)) (W.pathVec (word28 27))) (gram28 τ 22 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2, 3]) (by decide),
    show gram28 τ 22 27 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  apply ((walk_W19 h 1 3 2 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 3 2 21)).transport rfl rfl
  gram_nf

theorem gram_23_23 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 23)) (W.pathVec (word28 23))) (gram28 τ 23 23) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 2]) (by decide),
    show gram28 τ 23 23 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W04 h 2 3 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 3 1 3)).transport rfl rfl
  gram_nf

theorem gram_23_24 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 23)) (W.pathVec (word28 24))) (gram28 τ 23 24) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 2, 1]) (by decide),
    show gram28 τ 23 24 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0]), (-1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  apply ((walk_W15 h 2 3 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 3 1 23)).transport rfl rfl
  gram_nf

theorem gram_23_25 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 23)) (W.pathVec (word28 25))) (gram28 τ 23 25) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2]) (by decide),
    show gram28 τ 23 25 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  apply ((walk_W10 h 2 1 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 1 3 5)).transport rfl rfl
  gram_nf

theorem gram_23_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 23)) (W.pathVec (word28 26))) (gram28 τ 23 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 2, 1]) (by decide),
    show gram28 τ 23 26 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W09 h 2 3 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 3 1 20)).transport rfl rfl
  gram_nf

theorem gram_23_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 23)) (W.pathVec (word28 27))) (gram28 τ 23 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 2, 3]) (by decide),
    show gram28 τ 23 27 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  apply ((walk_W20 h 2 3 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 3 1 25)).transport rfl rfl
  gram_nf

theorem gram_24_24 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 24)) (W.pathVec (word28 24))) (gram28 τ 24 24) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 0, 2, 1]) (by decide),
    show gram28 τ 24 24 = TracePoly.eval τ [(1, [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W34 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 7)).transport rfl rfl
  gram_nf

theorem gram_24_25 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 24)) (W.pathVec (word28 25))) (gram28 τ 24 25) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 2]) (by decide),
    show gram28 τ 24 25 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]), (-1, [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_W25 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 38)).transport rfl rfl
  gram_nf

theorem gram_24_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 24)) (W.pathVec (word28 26))) (gram28 τ 24 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 2, 1]) (by decide),
    show gram28 τ 24 26 = TracePoly.eval τ [(1, [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  apply ((walk_W27 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 10)).transport rfl rfl
  gram_nf

theorem gram_24_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 24)) (W.pathVec (word28 27))) (gram28 τ 24 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 2, 3]) (by decide),
    show gram28 τ 24 27 = TracePoly.eval τ [(-2, [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])] from rfl]
  apply ((walk_W35 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 45)).transport rfl rfl
  gram_nf

theorem gram_25_25 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 25)) (W.pathVec (word28 25))) (gram28 τ 25 25) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 1, 2]) (by decide),
    show gram28 τ 25 25 = TracePoly.eval τ [(1, [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_S05 h 2 1 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 2 1 3 52)).transport rfl rfl
  gram_nf

theorem gram_25_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 25)) (W.pathVec (word28 26))) (gram28 τ 25 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2]) (by decide),
    show gram28 τ 25 26 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  apply ((walk_W20 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 25)).transport rfl rfl
  gram_nf

theorem gram_25_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 25)) (W.pathVec (word28 27))) (gram28 τ 25 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 2]) (by decide),
    show gram28 τ 25 27 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  apply ((walk_S06 h 3 2 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 3 2 1 53)).transport rfl rfl
  gram_nf

theorem gram_26_26 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 26)) (W.pathVec (word28 26))) (gram28 τ 26 26) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 2, 1]) (by decide),
    show gram28 τ 26 26 = TracePoly.eval τ [(1, [1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_S05 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 52)).transport rfl rfl
  gram_nf

theorem gram_26_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 26)) (W.pathVec (word28 27))) (gram28 τ 26 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2, 3]) (by decide),
    show gram28 τ 26 27 = TracePoly.eval τ [(-1, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0])] from rfl]
  apply ((walk_S16 h 1 2 3 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 1 2 3 63)).transport rfl rfl
  gram_nf

theorem gram_27_27 (h : ShortTableInput W τ ε) :
    Within (Real.sqrt ε) (gramCost τ) (W.form (W.pathVec (word28 27)) (W.pathVec (word28 27))) (gram28 τ 27 27) := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 2, 3]) (by decide),
    show gram28 τ 27 27 = TracePoly.eval τ [(1, [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  apply ((walk_S13 h 3 2 1 (by decide)).widen (Real.sqrt_nonneg ε)
    (caseCost_le τ 3 2 1 60)).transport rfl rfl
  gram_nf

end AlbertSequential.LengthSeven.LemmaA.WalkTolerance
