/- SPDX-License-Identifier: Apache-2.0
   Machine-generated file. -/
module

public import LengthSeven.GramTable.Walks
public import LengthSeven.GramTable.Table

/-! # Lemma A (lem:cer:gram28): Gram entries (rows of the words ending in B)

Each entry: `⟨[w_i], [w_j]⟩ = L(w_i w_j^rev)` (`form_pathVec`), where `w^rev` is `w` reversed;
`canon` of that walk equals `canon` of an instance of a walk lemma at concrete letters (`decide`),
then the walk lemma and the evaluation of the Gram-entry polynomial. -/

set_option autoImplicit false
@[expose] public section
noncomputable section
namespace AlbertSequential.LengthSeven.LemmaA

open AlbertSequential AlbertSequential.LengthSeven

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

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {W : WalkForm V} {τ : TraceData}

theorem gram_7_7 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 7)) = gram28 τ 7 7 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1]) (by decide),
    walk_W02 h 1 2 3 (by decide),
    show gram28 τ 7 7 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_8 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 8)) = gram28 τ 7 8 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2]) (by decide),
    walk_W03 h 1 2 3 (by decide),
    show gram28 τ 7 8 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_9 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 9)) = gram28 τ 7 9 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3]) (by decide),
    walk_W03 h 1 3 2 (by decide),
    show gram28 τ 7 9 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_10 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 10)) = gram28 τ 7 10 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 0, 3, 2]) (by decide),
    walk_W08 h 1 3 2 (by decide),
    show gram28 τ 7 10 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_11 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 11)) = gram28 τ 7 11 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3]) (by decide),
    walk_W05 h 1 2 3 (by decide),
    show gram28 τ 7 11 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_7_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 12)) = gram28 τ 7 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2]) (by decide),
    walk_W05 h 1 3 2 (by decide),
    show gram28 τ 7 12 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_7_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 13)) = gram28 τ 7 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1]) (by decide),
    walk_W10 h 1 2 3 (by decide),
    show gram28 τ 7 13 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 14)) = gram28 τ 7 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2]) (by decide),
    walk_W03 h 1 2 3 (by decide),
    show gram28 τ 7 14 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 15)) = gram28 τ 7 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3]) (by decide),
    walk_W05 h 1 2 3 (by decide),
    show gram28 τ 7 15 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_7_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 16)) = gram28 τ 7 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1]) (by decide),
    walk_W04 h 1 2 3 (by decide),
    show gram28 τ 7 16 = TracePoly.eval τ [(1, [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 17)) = gram28 τ 7 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 1, 3]) (by decide),
    walk_W15 h 1 2 3 (by decide),
    show gram28 τ 7 17 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]), (-1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_7_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 18)) = gram28 τ 7 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1]) (by decide),
    walk_W10 h 1 2 3 (by decide),
    show gram28 τ 7 18 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 19)) = gram28 τ 7 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 3]) (by decide),
    walk_W09 h 1 2 3 (by decide),
    show gram28 τ 7 19 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 20)) = gram28 τ 7 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2]) (by decide),
    walk_W20 h 1 2 3 (by decide),
    show gram28 τ 7 20 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_7_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 21)) = gram28 τ 7 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3]) (by decide),
    walk_W03 h 1 3 2 (by decide),
    show gram28 τ 7 21 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 22)) = gram28 τ 7 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1]) (by decide),
    walk_W04 h 1 3 2 (by decide),
    show gram28 τ 7 22 = TracePoly.eval τ [(1, [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 23)) = gram28 τ 7 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2]) (by decide),
    walk_W05 h 1 3 2 (by decide),
    show gram28 τ 7 23 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_7_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 24)) = gram28 τ 7 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1]) (by decide),
    walk_W18 h 1 2 3 (by decide),
    show gram28 τ 7 24 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_7_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 25)) = gram28 τ 7 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2]) (by decide),
    walk_W09 h 1 3 2 (by decide),
    show gram28 τ 7 25 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 26)) = gram28 τ 7 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1]) (by decide),
    walk_W10 h 1 2 3 (by decide),
    show gram28 τ 7 26 = TracePoly.eval τ [(1, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_7_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 7)) (W.pathVec (word28 27)) = gram28 τ 7 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2, 3]) (by decide),
    walk_W19 h 1 3 2 (by decide),
    show gram28 τ 7 27 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_8_8 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 8)) = gram28 τ 8 8 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2]) (by decide),
    walk_W04 h 2 1 3 (by decide),
    show gram28 τ 8 8 = TracePoly.eval τ [(1, [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_9 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 9)) = gram28 τ 8 9 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3]) (by decide),
    walk_W05 h 2 1 3 (by decide),
    show gram28 τ 8 9 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_8_10 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 10)) = gram28 τ 8 10 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 0, 3, 2]) (by decide),
    walk_W18 h 2 1 3 (by decide),
    show gram28 τ 8 10 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_8_11 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 11)) = gram28 τ 8 11 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3]) (by decide),
    walk_W09 h 2 1 3 (by decide),
    show gram28 τ 8 11 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 12)) = gram28 τ 8 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2]) (by decide),
    walk_W10 h 2 1 3 (by decide),
    show gram28 τ 8 12 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 13)) = gram28 τ 8 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3, 1]) (by decide),
    walk_W19 h 2 1 3 (by decide),
    show gram28 τ 8 13 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_8_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 14)) = gram28 τ 8 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2]) (by decide),
    walk_W04 h 2 1 3 (by decide),
    show gram28 τ 8 14 = TracePoly.eval τ [(1, [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 15)) = gram28 τ 8 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3]) (by decide),
    walk_W09 h 2 1 3 (by decide),
    show gram28 τ 8 15 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 16)) = gram28 τ 8 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 2]) (by decide),
    walk_S01 h 1 2 3 (by decide),
    show gram28 τ 8 16 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 17)) = gram28 τ 8 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 2, 1, 2]) (by decide),
    walk_W28 h 3 1 2 (by decide),
    show gram28 τ 8 17 = TracePoly.eval τ [(1, [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 18)) = gram28 τ 8 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3, 1]) (by decide),
    walk_W19 h 2 1 3 (by decide),
    show gram28 τ 8 18 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_8_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 19)) = gram28 τ 8 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 1, 3]) (by decide),
    walk_S02 h 2 1 3 (by decide),
    show gram28 τ 8 19 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_8_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 20)) = gram28 τ 8 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3, 1, 2]) (by decide),
    walk_S04 h 2 1 3 (by decide),
    show gram28 τ 8 20 = TracePoly.eval τ [(1, [0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 21)) = gram28 τ 8 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3]) (by decide),
    walk_W05 h 2 1 3 (by decide),
    show gram28 τ 8 21 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_8_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 22)) = gram28 τ 8 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2]) (by decide),
    walk_W09 h 1 3 2 (by decide),
    show gram28 τ 8 22 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 23)) = gram28 τ 8 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2]) (by decide),
    walk_W10 h 2 1 3 (by decide),
    show gram28 τ 8 23 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 24)) = gram28 τ 8 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 2]) (by decide),
    walk_W25 h 1 2 3 (by decide),
    show gram28 τ 8 24 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]), (-1, [0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 25)) = gram28 τ 8 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 1, 2]) (by decide),
    walk_S05 h 2 1 3 (by decide),
    show gram28 τ 8 25 = TracePoly.eval τ [(1, [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_8_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 26)) = gram28 τ 8 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2]) (by decide),
    walk_W20 h 1 2 3 (by decide),
    show gram28 τ 8 26 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_8_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 8)) (W.pathVec (word28 27)) = gram28 τ 8 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 2]) (by decide),
    walk_S06 h 3 2 1 (by decide),
    show gram28 τ 8 27 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_9 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 9)) = gram28 τ 9 9 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3]) (by decide),
    walk_W04 h 3 1 2 (by decide),
    show gram28 τ 9 9 = TracePoly.eval τ [(1, [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_10 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 10)) = gram28 τ 9 10 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 3, 2]) (by decide),
    walk_W15 h 3 1 2 (by decide),
    show gram28 τ 9 10 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (-1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_9_11 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 11)) = gram28 τ 9 11 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 3]) (by decide),
    walk_W10 h 3 1 2 (by decide),
    show gram28 τ 9 11 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 12)) = gram28 τ 9 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 2]) (by decide),
    walk_W09 h 3 1 2 (by decide),
    show gram28 τ 9 12 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 13)) = gram28 τ 9 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3]) (by decide),
    walk_W20 h 1 3 2 (by decide),
    show gram28 τ 9 13 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_9_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 14)) = gram28 τ 9 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3]) (by decide),
    walk_W05 h 2 1 3 (by decide),
    show gram28 τ 9 14 = TracePoly.eval τ [(1, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_9_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 15)) = gram28 τ 9 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 3]) (by decide),
    walk_W10 h 3 1 2 (by decide),
    show gram28 τ 9 15 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 16)) = gram28 τ 9 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 3]) (by decide),
    walk_W09 h 1 2 3 (by decide),
    show gram28 τ 9 16 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 17)) = gram28 τ 9 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 2, 1, 3]) (by decide),
    walk_W27 h 3 1 2 (by decide),
    show gram28 τ 9 17 = TracePoly.eval τ [(1, [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 18)) = gram28 τ 9 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3]) (by decide),
    walk_W20 h 1 3 2 (by decide),
    show gram28 τ 9 18 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_9_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 19)) = gram28 τ 9 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 1, 3]) (by decide),
    walk_S05 h 3 1 2 (by decide),
    show gram28 τ 9 19 = TracePoly.eval τ [(1, [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 20)) = gram28 τ 9 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2, 1, 3]) (by decide),
    walk_S16 h 2 1 3 (by decide),
    show gram28 τ 9 20 = TracePoly.eval τ [(-1, [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_9_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 21)) = gram28 τ 9 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3]) (by decide),
    walk_W04 h 3 1 2 (by decide),
    show gram28 τ 9 21 = TracePoly.eval τ [(1, [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 22)) = gram28 τ 9 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 3]) (by decide),
    walk_S01 h 1 3 2 (by decide),
    show gram28 τ 9 22 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 23)) = gram28 τ 9 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 2]) (by decide),
    walk_W09 h 3 1 2 (by decide),
    show gram28 τ 9 23 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 24)) = gram28 τ 9 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 3]) (by decide),
    walk_W26 h 1 2 3 (by decide),
    show gram28 τ 9 24 = TracePoly.eval τ [(1, [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_9_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 25)) = gram28 τ 9 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 1, 2]) (by decide),
    walk_S02 h 3 1 2 (by decide),
    show gram28 τ 9 25 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_9_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 26)) = gram28 τ 9 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 2, 1]) (by decide),
    walk_W19 h 3 1 2 (by decide),
    show gram28 τ 9 26 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_9_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 9)) (W.pathVec (word28 27)) = gram28 τ 9 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 1, 2, 3]) (by decide),
    walk_S03 h 3 1 2 (by decide),
    show gram28 τ 9 27 = TracePoly.eval τ [(1, [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_10 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 10)) = gram28 τ 10 10 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 0, 3, 2]) (by decide),
    walk_W34 h 2 3 1 (by decide),
    show gram28 τ 10 10 = TracePoly.eval τ [(1, [1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_11 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 11)) = gram28 τ 10 11 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 3]) (by decide),
    walk_W25 h 2 3 1 (by decide),
    show gram28 τ 10 11 = TracePoly.eval τ [(-1, [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_10_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 12)) = gram28 τ 10 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 2]) (by decide),
    walk_W27 h 2 3 1 (by decide),
    show gram28 τ 10 12 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 13)) = gram28 τ 10 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 3, 1]) (by decide),
    walk_W35 h 2 3 1 (by decide),
    show gram28 τ 10 13 = TracePoly.eval τ [(-2, [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])] from rfl]
  gram_nf

theorem gram_10_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 14)) = gram28 τ 10 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 0, 3, 2]) (by decide),
    walk_W18 h 2 1 3 (by decide),
    show gram28 τ 10 14 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_10_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 15)) = gram28 τ 10 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 3]) (by decide),
    walk_W25 h 2 3 1 (by decide),
    show gram28 τ 10 15 = TracePoly.eval τ [(-1, [0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_10_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 16)) = gram28 τ 10 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 1]) (by decide),
    walk_W26 h 2 3 1 (by decide),
    show gram28 τ 10 16 = TracePoly.eval τ [(1, [1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 17)) = gram28 τ 10 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 0, 1, 3]) (by decide),
    walk_W45 h 2 3 1 (by decide),
    show gram28 τ 10 17 = TracePoly.eval τ [(4, [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0]), (-2, [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]), (-2, [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]), (1, [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 18)) = gram28 τ 10 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 3, 1]) (by decide),
    walk_W35 h 2 3 1 (by decide),
    show gram28 τ 10 18 = TracePoly.eval τ [(-2, [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]), (1, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])] from rfl]
  gram_nf

theorem gram_10_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 19)) = gram28 τ 10 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 1, 3]) (by decide),
    walk_W36 h 2 3 1 (by decide),
    show gram28 τ 10 19 = TracePoly.eval τ [(2, [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (-1, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_10_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 20)) = gram28 τ 10 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 2, 3, 1, 2]) (by decide),
    walk_W46 h 2 3 1 (by decide),
    show gram28 τ 10 20 = TracePoly.eval τ [(-1, [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]), (2, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_10_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 21)) = gram28 τ 10 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 3, 2]) (by decide),
    walk_W15 h 3 1 2 (by decide),
    show gram28 τ 10 21 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (-1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_10_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 22)) = gram28 τ 10 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 1]) (by decide),
    walk_W28 h 2 3 1 (by decide),
    show gram28 τ 10 22 = TracePoly.eval τ [(1, [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 23)) = gram28 τ 10 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 2]) (by decide),
    walk_W27 h 2 3 1 (by decide),
    show gram28 τ 10 23 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 24)) = gram28 τ 10 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 0, 3, 2]) (by decide),
    walk_W45 h 1 2 3 (by decide),
    show gram28 τ 10 24 = TracePoly.eval τ [(4, [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0]), (-2, [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]), (-2, [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0]), (1, [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_10_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 25)) = gram28 τ 10 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 1, 2]) (by decide),
    walk_W38 h 2 3 1 (by decide),
    show gram28 τ 10 25 = TracePoly.eval τ [(1, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_10_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 26)) = gram28 τ 10 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 2, 1]) (by decide),
    walk_W37 h 2 3 1 (by decide),
    show gram28 τ 10 26 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0]), (2, [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0]), (-2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])] from rfl]
  gram_nf

theorem gram_10_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 10)) (W.pathVec (word28 27)) = gram28 τ 10 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 0, 1, 3, 1, 2, 3]) (by decide),
    walk_W47 h 2 3 1 (by decide),
    show gram28 τ 10 27 = TracePoly.eval τ [(-1, [0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_11_11 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 11)) = gram28 τ 11 11 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 2, 3]) (by decide),
    walk_S05 h 3 2 1 (by decide),
    show gram28 τ 11 11 = TracePoly.eval τ [(1, [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 12)) = gram28 τ 11 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 2, 3]) (by decide),
    walk_W20 h 2 3 1 (by decide),
    show gram28 τ 11 12 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_11_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 13)) = gram28 τ 11 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 3]) (by decide),
    walk_S06 h 1 3 2 (by decide),
    show gram28 τ 11 13 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 14)) = gram28 τ 11 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3]) (by decide),
    walk_W09 h 2 1 3 (by decide),
    show gram28 τ 11 14 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 15)) = gram28 τ 11 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 2, 3]) (by decide),
    walk_S05 h 3 2 1 (by decide),
    show gram28 τ 11 15 = TracePoly.eval τ [(1, [0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 16)) = gram28 τ 11 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 2, 3]) (by decide),
    walk_S02 h 1 2 3 (by decide),
    show gram28 τ 11 16 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_11_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 17)) = gram28 τ 11 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 2, 1, 2, 3]) (by decide),
    walk_W38 h 3 1 2 (by decide),
    show gram28 τ 11 17 = TracePoly.eval τ [(1, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_11_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 18)) = gram28 τ 11 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 3]) (by decide),
    walk_S06 h 1 3 2 (by decide),
    show gram28 τ 11 18 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 19)) = gram28 τ 11 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 1, 2, 3]) (by decide),
    walk_S07 h 3 1 2 (by decide),
    show gram28 τ 11 19 = TracePoly.eval τ [(1, [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 20)) = gram28 τ 11 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2, 1, 2, 3]) (by decide),
    walk_S08 h 2 1 3 (by decide),
    show gram28 τ 11 20 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_11_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 21)) = gram28 τ 11 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 2, 3]) (by decide),
    walk_W10 h 3 1 2 (by decide),
    show gram28 τ 11 21 = TracePoly.eval τ [(1, [0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 22)) = gram28 τ 11 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2, 3]) (by decide),
    walk_W19 h 1 3 2 (by decide),
    show gram28 τ 11 22 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_11_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 23)) = gram28 τ 11 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 2, 3]) (by decide),
    walk_W20 h 2 3 1 (by decide),
    show gram28 τ 11 23 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_11_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 24)) = gram28 τ 11 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 2, 3]) (by decide),
    walk_W35 h 1 2 3 (by decide),
    show gram28 τ 11 24 = TracePoly.eval τ [(-2, [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0]), (1, [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0])] from rfl]
  gram_nf

theorem gram_11_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 25)) = gram28 τ 11 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 2]) (by decide),
    walk_S06 h 3 2 1 (by decide),
    show gram28 τ 11 25 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_11_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 26)) = gram28 τ 11 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2, 3]) (by decide),
    walk_S16 h 1 2 3 (by decide),
    show gram28 τ 11 26 = TracePoly.eval τ [(-1, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_11_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 11)) (W.pathVec (word28 27)) = gram28 τ 11 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 2, 3]) (by decide),
    walk_S13 h 3 2 1 (by decide),
    show gram28 τ 11 27 = TracePoly.eval τ [(1, [0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_12 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 12)) = gram28 τ 12 12 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 3, 2]) (by decide),
    walk_S05 h 2 3 1 (by decide),
    show gram28 τ 12 12 = TracePoly.eval τ [(1, [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 13)) = gram28 τ 12 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3, 2]) (by decide),
    walk_S16 h 1 3 2 (by decide),
    show gram28 τ 12 13 = TracePoly.eval τ [(-1, [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_12_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 14)) = gram28 τ 12 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2]) (by decide),
    walk_W10 h 2 1 3 (by decide),
    show gram28 τ 12 14 = TracePoly.eval τ [(1, [0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 15)) = gram28 τ 12 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 2, 3]) (by decide),
    walk_W20 h 2 3 1 (by decide),
    show gram28 τ 12 15 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_12_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 16)) = gram28 τ 12 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 3, 2]) (by decide),
    walk_W19 h 1 2 3 (by decide),
    show gram28 τ 12 16 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_12_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 17)) = gram28 τ 12 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 2, 1, 3, 2]) (by decide),
    walk_W37 h 3 1 2 (by decide),
    show gram28 τ 12 17 = TracePoly.eval τ [(2, [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0]), (2, [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]), (-1, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0]), (-2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1])] from rfl]
  gram_nf

theorem gram_12_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 18)) = gram28 τ 12 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3, 2]) (by decide),
    walk_S16 h 1 3 2 (by decide),
    show gram28 τ 12 18 = TracePoly.eval τ [(-1, [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_12_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 19)) = gram28 τ 12 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 2, 1, 3]) (by decide),
    walk_S06 h 2 3 1 (by decide),
    show gram28 τ 12 19 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 20)) = gram28 τ 12 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2, 1, 3, 2]) (by decide),
    walk_S17 h 2 1 3 (by decide),
    show gram28 τ 12 20 = TracePoly.eval τ [(2, [0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]), (-1, [0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 21)) = gram28 τ 12 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 3, 2]) (by decide),
    walk_W09 h 3 1 2 (by decide),
    show gram28 τ 12 21 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 22)) = gram28 τ 12 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 3, 2]) (by decide),
    walk_S02 h 1 3 2 (by decide),
    show gram28 τ 12 22 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_12_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 23)) = gram28 τ 12 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 3, 1, 3, 2]) (by decide),
    walk_S05 h 2 3 1 (by decide),
    show gram28 τ 12 23 = TracePoly.eval τ [(1, [0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 24)) = gram28 τ 12 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 3, 2]) (by decide),
    walk_W36 h 1 2 3 (by decide),
    show gram28 τ 12 24 = TracePoly.eval τ [(2, [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0]), (-1, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_12_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 25)) = gram28 τ 12 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 1, 3, 2]) (by decide),
    walk_S07 h 2 1 3 (by decide),
    show gram28 τ 12 25 = TracePoly.eval τ [(1, [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 26)) = gram28 τ 12 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 3, 2]) (by decide),
    walk_S06 h 1 2 3 (by decide),
    show gram28 τ 12 26 = TracePoly.eval τ [(1, [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_12_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 12)) (W.pathVec (word28 27)) = gram28 τ 12 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 2, 1, 3, 1, 3, 2]) (by decide),
    walk_S09 h 3 2 1 (by decide),
    show gram28 τ 12 27 = TracePoly.eval τ [(2, [0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_13_13 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 13)) = gram28 τ 13 13 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 3, 1]) (by decide),
    walk_S13 h 1 3 2 (by decide),
    show gram28 τ 13 13 = TracePoly.eval τ [(1, [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_14 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 14)) = gram28 τ 13 14 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 2, 3, 1]) (by decide),
    walk_W19 h 2 1 3 (by decide),
    show gram28 τ 13 14 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_13_15 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 15)) = gram28 τ 13 15 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 3]) (by decide),
    walk_S06 h 1 3 2 (by decide),
    show gram28 τ 13 15 = TracePoly.eval τ [(1, [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_16 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 16)) = gram28 τ 13 16 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 1, 2, 3, 1]) (by decide),
    walk_S03 h 1 2 3 (by decide),
    show gram28 τ 13 16 = TracePoly.eval τ [(1, [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_17 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 17)) = gram28 τ 13 17 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [3, 1, 0, 2, 1, 2, 3, 1]) (by decide),
    walk_W47 h 3 1 2 (by decide),
    show gram28 τ 13 17 = TracePoly.eval τ [(2, [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1]), (-1, [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_18 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 18)) = gram28 τ 13 18 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 3, 1]) (by decide),
    walk_S13 h 1 3 2 (by decide),
    show gram28 τ 13 18 = TracePoly.eval τ [(1, [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_19 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 19)) = gram28 τ 13 19 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 2, 1, 3]) (by decide),
    walk_S09 h 1 3 2 (by decide),
    show gram28 τ 13 19 = TracePoly.eval τ [(2, [0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_13_20 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 20)) = gram28 τ 13 20 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [2, 1, 3, 2, 1, 2, 3, 1]) (by decide),
    walk_S14 h 2 1 3 (by decide),
    show gram28 τ 13 20 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_21 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 21)) = gram28 τ 13 21 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3]) (by decide),
    walk_W20 h 1 3 2 (by decide),
    show gram28 τ 13 21 = TracePoly.eval τ [(2, [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0]), (-1, [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0])] from rfl]
  gram_nf

theorem gram_13_22 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 22)) = gram28 τ 13 22 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 1, 2, 3, 1]) (by decide),
    walk_S04 h 1 3 2 (by decide),
    show gram28 τ 13 22 = TracePoly.eval τ [(1, [1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_23 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 23)) = gram28 τ 13 23 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3, 2]) (by decide),
    walk_S16 h 1 3 2 (by decide),
    show gram28 τ 13 23 = TracePoly.eval τ [(-1, [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_13_24 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 24)) = gram28 τ 13 24 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 0, 3, 1, 2, 3, 1]) (by decide),
    walk_W46 h 1 2 3 (by decide),
    show gram28 τ 13 24 = TracePoly.eval τ [(-1, [1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0]), (2, [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0])] from rfl]
  gram_nf

theorem gram_13_25 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 25)) = gram28 τ 13 25 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3, 1, 2]) (by decide),
    walk_S08 h 1 3 2 (by decide),
    show gram28 τ 13 25 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1])] from rfl]
  gram_nf

theorem gram_13_26 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 26)) = gram28 τ 13 26 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 2, 3, 1, 2, 3, 1]) (by decide),
    walk_S17 h 1 2 3 (by decide),
    show gram28 τ 13 26 = TracePoly.eval τ [(2, [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]), (-1, [1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0])] from rfl]
  gram_nf

theorem gram_13_27 (h : UsedRules W τ) :
    W.form (W.pathVec (word28 13)) (W.pathVec (word28 27)) = gram28 τ 13 27 := by
  rw [W.form_pathVec, L_eq_of_canon W (b := [1, 3, 2, 1, 3, 1, 2, 3]) (by decide),
    walk_S14 h 1 3 2 (by decide),
    show gram28 τ 13 27 = TracePoly.eval τ [(1, [0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0])] from rfl]
  gram_nf


end AlbertSequential.LengthSeven.LemmaA
