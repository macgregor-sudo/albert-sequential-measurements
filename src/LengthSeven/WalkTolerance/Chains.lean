/- SPDX-License-Identifier: Apache-2.0
   Error propagation for the reduction rules on histories. -/
module

public import LengthSeven.WalkToleranceSteps

set_option autoImplicit false
set_option maxRecDepth 4000
set_option linter.unusedVariables false
@[expose] public section
noncomputable section
namespace AlbertSequential.LengthSeven.LemmaA.WalkTolerance

open AlbertSequential AlbertSequential.LengthSeven.LemmaA
open WalkForm ShortTableInput

set_option hygiene false in
/-- Unfold pattern evaluation and chains; sort the arguments of the symbols `o`, `R`, `ω`. -/
local macro "walk_nf" : tactic =>
  `(tactic| (try simp only [List.map_cons, List.map_nil, PL.ev_A, PL.ev_X, PL.ev_Y, PL.ev_Z,
    List.getLastD_cons, List.getLastD_nil, TraceData.chainProd, WalkForm.L_nil,
    τ.o_symm x 0,
    τ.o_symm y 0,
    τ.o_symm z 0,
    τ.o_symm y x,
    τ.o_symm z x,
    τ.o_symm z y,
    R_213 τ 0 x y,
    R_132 τ 0 x y,
    R_231 τ 0 x y,
    R_312 τ 0 x y,
    R_321 τ 0 x y,
    R_213 τ 0 x z,
    R_132 τ 0 x z,
    R_231 τ 0 x z,
    R_312 τ 0 x z,
    R_321 τ 0 x z,
    R_213 τ 0 y z,
    R_132 τ 0 y z,
    R_231 τ 0 y z,
    R_312 τ 0 y z,
    R_321 τ 0 y z,
    R_213 τ x y z,
    R_132 τ x y z,
    R_231 τ x y z,
    R_312 τ x y z,
    R_321 τ x y z] at *))

private theorem of_abs {d C a : ℝ} (h : |a| ≤ C * d) : Within d C a 0 := by
  simpa only [Within, sub_zero] using h

private theorem finish_defect {d C a b e : ℝ} (h : Within d C e 0) (he : a = b + e) :
    Within d C a b := by
  simpa only [Within, he, add_sub_cancel_left, sub_zero] using h

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {W : WalkForm V} {τ : TraceData} {ε : ℝ}

def walk_W01Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  0

theorem walk_W01 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W01Cost τ x y z) (W.L []) (1) := by
  simp [Within, walk_W01Cost, W.L_nil]

def walk_W02Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (1)

theorem walk_W02 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W02Cost τ x y z) (W.L [x]) (τ.o 0 x) := by
  have s1 := stepYWithin (x := x) (y := y) (z := z) (u := [.X]) h (cover_e3 x y z hxyz (.chain [.X]) (by decide)) [.X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W02Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W03Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W03 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W03Cost τ x y z) (W.L [x, y]) (τ.R 0 x y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := []) (a := .X) (n := .Y) (r := []) h (cover_e3 x y z hxyz (.delete [] .X .Y []) (by decide)) [.X, .Y] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W03Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W04Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (1)

theorem walk_W04 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W04Cost τ x y z) (W.L [x, y, x]) (τ.o 0 x * τ.o x y) := by
  have s1 := stepYWithin (x := x) (y := y) (z := z) (u := [.X, .Y]) h (cover_e3 x y z hxyz (.chain [.X, .Y]) (by decide)) [.X, .Y, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W04Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W05Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |((1 / 2) : ℝ)| * (r3Cost τ)

theorem walk_W05 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W05Cost τ x y z) (W.L [x, y, z]) (τ.om y) := by
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .Z) (b := .Y) (c := .X) h (PL.ord hxyz .Z .Y .X rfl) [] [.X, .Y, .Z] [.X, .Y, .Z] [] (by decide) (by decide) (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W05Cost] using ((of_abs bs1).scale ((1 / 2))))
  walk_nf
  linear_combination ((1 / 2)) * eqs1

def walk_W10Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W10 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W10Cost τ x y z) (W.L [x, y, z, x]) (τ.R x y z * τ.o 0 x) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X]) (a := .Y) (n := .Z) (r := []) h (cover_e3 x y z hxyz (.delete [.X] .Y .Z []) (by decide)) [.X, .Y, .Z, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W10Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W16Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (1)

theorem walk_W16 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W16Cost τ x y z) (W.L [x, y, 0, y, x]) (τ.o 0 x * τ.o 0 y * τ.o x y) := by
  have s1 := stepYWithin (x := x) (y := y) (z := z) (u := [.X, .Y, .A]) h (cover_e3 x y z hxyz (.chain [.X, .Y, .A]) (by decide)) [.X, .Y, .A, .Y, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W16Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W34Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (1)

theorem walk_W34 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W34Cost τ x y z) (W.L [x, y, 0, z, 0, y, x]) (τ.o 0 x * τ.o 0 y * τ.o 0 z * τ.o x y) := by
  have s1 := stepYWithin (x := x) (y := y) (z := z) (u := [.X, .Y, .A, .Z]) h (cover_e3 x y z hxyz (.chain [.X, .Y, .A, .Z]) (by decide)) [.X, .Y, .A, .Z, .A, .Y, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W34Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W23Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W23 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W23Cost τ x y z) (W.L [x, y, 0, y, x, z]) (τ.R 0 x z * τ.o 0 y * τ.o x y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := []) (a := .Z) (n := .X) (r := [.Y, .A]) h (cover_e3 x y z hxyz (.delete [] .Z .X [.Y, .A]) (by decide)) [.X, .Y, .A, .Y, .X, .Z] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W23Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W24Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W24 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W24Cost τ x y z) (W.L [x, y, 0, y, z, x]) (τ.R x y z * τ.o 0 x * τ.o 0 y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X]) (a := .Z) (n := .Y) (r := [.A]) h (cover_e3 x y z hxyz (.delete [.X] .Z .Y [.A]) (by decide)) [.X, .Y, .A, .Y, .Z, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W24Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W27Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W27 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W27Cost τ x y z) (W.L [x, y, 0, z, y, x]) (τ.R 0 y z * τ.o 0 x * τ.o x y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X, .Y]) (a := .A) (n := .Z) (r := []) h (cover_e3 x y z hxyz (.delete [.X, .Y] .A .Z []) (by decide)) [.X, .Y, .A, .Z, .Y, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W27Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W41Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W41 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W41Cost τ x y z) (W.L [x, y, 0, z, 0, y, x, z]) (τ.R 0 x z * τ.o 0 y * τ.o 0 z * τ.o x y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := []) (a := .Z) (n := .X) (r := [.Y, .A, .Z]) h (cover_e3 x y z hxyz (.delete [] .Z .X [.Y, .A, .Z]) (by decide)) [.X, .Y, .A, .Z, .A, .Y, .X, .Z] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W41Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W42Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W42 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W42Cost τ x y z) (W.L [x, y, 0, z, 0, y, z, x]) (τ.R x y z * τ.o 0 x * τ.o 0 y * τ.o 0 z) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X]) (a := .Z) (n := .Y) (r := [.A, .Z]) h (cover_e3 x y z hxyz (.delete [.X] .Z .Y [.A, .Z]) (by decide)) [.X, .Y, .A, .Z, .A, .Y, .Z, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W42Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W44Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(1 : ℝ)| * (3 / 2)

theorem walk_W44 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W44Cost τ x y z) (W.L [x, y, 0, z, 0, z, y, x]) (τ.R 0 y z * τ.o 0 x * τ.o 0 z * τ.o x y) := by
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X, .Y]) (a := .A) (n := .Z) (r := [.A]) h (cover_e3 x y z hxyz (.delete [.X, .Y] .A .Z [.A]) (by decide)) [.X, .Y, .A, .Z, .A, .Z, .Y, .X] (by decide)
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W44Cost] using ((of_abs bs1).scale (1)))
  walk_nf
  linear_combination (1) * eqs1

def walk_W06Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W03Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W06 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W06Cost τ x y z) (W.L [x, 0, x, y]) (τ.R 0 x y * τ.o 0 x) := by
  have k1 := walk_W03 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.X, .Y, .A] [.X, .A, .X, .Y] [.X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W06Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W07Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W03Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W07 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W07Cost τ x y z) (W.L [x, 0, y, x]) (τ.R 0 x y * τ.o 0 x) := by
  have k1 := walk_W03 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.Y, .X, .A] [.X, .A, .Y, .X] [.X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W07Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W08Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W03Cost τ y z x) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W08 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W08Cost τ x y z) (W.L [x, 0, y, z]) (τ.R 0 y z * τ.o 0 x) := by
  have k1 := walk_W03 h y z x (PL.ord hxyz .Y .Z .X rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.Y, .Z, .A] [.X, .A, .Y, .Z] [.Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W08Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W11Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W05Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W11 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W11Cost τ x y z) (W.L [x, 0, x, y, z]) (τ.o 0 x * τ.om y) := by
  have k1 := walk_W05 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.X, .Y, .Z, .A] [.X, .A, .X, .Y, .Z] [.X, .Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W11Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W12Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W05Cost τ y x z) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W12 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W12Cost τ x y z) (W.L [x, 0, y, x, z]) (τ.o 0 x * τ.om x) := by
  have k1 := walk_W05 h y x z (PL.ord hxyz .Y .X .Z rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.Y, .X, .Z, .A] [.X, .A, .Y, .X, .Z] [.Y, .X, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W12Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W13Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W05Cost τ x z y) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W13 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W13Cost τ x y z) (W.L [x, 0, y, z, x]) (τ.o 0 x * τ.om z) := by
  have k1 := walk_W05 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.Y, .Z, .X, .A] [.X, .A, .Y, .Z, .X] [.X, .Z, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W13Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W09Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W03Cost τ x z y) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_W09 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W09Cost τ x y z) (W.L [x, y, x, z]) (τ.R 0 x z * τ.o x y) := by
  have k1 := walk_W03 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Z, .A] [.X, .Y, .X, .Z] [.X, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W09Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_W19Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W05Cost τ x z y) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_W19 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W19Cost τ x y z) (W.L [x, y, x, z, y]) (τ.o x y * τ.om z) := by
  have k1 := walk_W05 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Z, .Y, .A] [.X, .Y, .X, .Z, .Y] [.X, .Z, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W19Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_W14Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x y : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W16Cost τ y x z) + |(1 : ℝ)| * (stepR2Cost τ 0 y x)

theorem walk_W14 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W14Cost τ x y z) (W.L [x, y, 0, x, y]) (2 * τ.R 0 x y ^ 2 - τ.o 0 x * τ.o 0 y * τ.o x y) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W16 h y x z (PL.ord hxyz .Y .X .Z rfl)
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .A) (s := .Y) (m := .X) h (cover_e3 x y z hxyz (.r2 [] .A .Y .X) (by decide)) [.X, .Y, .A] [.Y, .X, .A, .X, .Y] [.X, .Y, .A, .X, .Y] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W14Cost] using ((((of_abs bk1).scale (2 * τ.R 0 x y)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x y) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W15Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x y : ℝ)| * (walk_W03Cost τ x z y) + |(-1 : ℝ)| * (walk_W12Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ x y 0)

theorem walk_W15 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W15Cost τ x y z) (W.L [x, y, 0, x, z]) (2 * τ.R 0 x y * τ.R 0 x z - τ.o 0 x * τ.om x) := by
  have k1 := walk_W03 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have k2 := walk_W12 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .X) (s := .Y) (m := .A) h (cover_e3 x y z hxyz (.r2 [] .X .Y .A) (by decide)) [.Z, .A] [.X, .Y, .A, .X, .Z] [.X, .A, .Y, .X, .Z] [.X, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W15Cost] using ((((of_abs bk1).scale (2 * τ.R 0 x y)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x y) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W18Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x z : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W15Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ 0 x z)

theorem walk_W18 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W18Cost τ x y z) (W.L [x, y, 0, z, x]) (τ.o 0 x * τ.om x) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W15 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .A) (s := .X) (m := .Z) h (cover_e3 x y z hxyz (.r2 [] .A .X .Z) (by decide)) [.Y, .X, .A] [.X, .Y, .A, .Z, .X] [.X, .Y, .A, .X, .Z] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W18Cost] using ((((of_abs bk1).scale (2 * τ.R 0 x z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W20Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R x y z : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W19Cost τ y x z) + |(1 : ℝ)| * (stepR2Cost τ x z y)

theorem walk_W20 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W20Cost τ x y z) (W.L [x, y, z, x, y]) (2 * τ.R 0 x y * τ.R x y z - τ.o x y * τ.om z) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W19 h y x z (PL.ord hxyz .Y .X .Z rfl)
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.Y]) (q := .X) (s := .Z) (m := .Y) h (cover_e3 x y z hxyz (.r2 [.Y] .X .Z .Y) (by decide)) [.A] [.X, .Y, .Z, .X, .Y] [.Y, .X, .Y, .Z, .X] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W20Cost] using ((((of_abs bk1).scale (2 * τ.R x y z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R x y z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_X01Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.om x : ℝ)| * (walk_W05Cost τ x y z) + |(-τ.o 0 z : ℝ)| * (walk_W20Cost τ x y z) + |(-1 : ℝ)| * (r1Cost τ z 0) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_X01 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_X01Cost τ x y z) (W.L [x, y, z, 0, y, x, z]) (-2 * τ.R 0 x y * τ.R x y z * τ.o 0 z + τ.o 0 z * τ.o x y * τ.om z + 2 * τ.om x * τ.om y) := by
  have k1 := walk_W05 h x y z hxyz
  have k2 := walk_W20 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y, .X]) (q := .Z) (v := .A) h (cover_e3 x y z hxyz (.r1 [.Y, .X] .Z .A) (by decide)) [.Y, .X, .A] [.X, .Y, .Z, .A, .Z, .X, .Y] [.X, .Y, .Z, .X, .Y] (by decide) (by decide)
  have s2 := stepL2Within (x := x) (y := y) (z := z) (a := .Z) (b := .X) (c := .Y) h (PL.ord hxyz .Z .X .Y rfl) [.Z, .Y, .X, .A] [.X, .Y, .Z, .A, .Y, .X, .Z] [.X, .Y, .Z, .A, .Z, .X, .Y] [.X, .Y, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  obtain ⟨es2, eqs2, bs2⟩ := Within.defect s2
  apply finish_defect (by simpa [walk_X01Cost] using (((((of_abs bk1).scale (2 * τ.om x)).add ((of_abs bk2).scale (-τ.o 0 z))).add ((of_abs bs1).scale (-1))).add ((of_abs bs2).scale (1))))
  walk_nf
  linear_combination (2 * τ.om x) * eqk1 + (-τ.o 0 z) * eqk2 + (-1) * eqs1 + (1) * eqs2

def walk_W17Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 y : ℝ)| * (walk_W05Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ y 0)

theorem walk_W17 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W17Cost τ x y z) (W.L [x, y, 0, y, z]) (τ.o 0 y * τ.om y) := by
  have k1 := walk_W05 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Z]) (q := .Y) (v := .A) h (cover_e3 x y z hxyz (.r1 [.Z] .Y .A) (by decide)) [.X, .A] [.X, .Y, .A, .Y, .Z] [.X, .Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W17Cost] using (((of_abs bk1).scale (τ.o 0 y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 y) * eqk1 + (1) * eqs1

def walk_W26Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x z : ℝ)| * (walk_W08Cost τ z y x) + |(1 : ℝ)| * (r1Cost τ z x)

theorem walk_W26 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W26Cost τ x y z) (W.L [x, y, 0, z, x, z]) (τ.R 0 x y * τ.o 0 z * τ.o x z) := by
  have k1 := walk_W08 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .Z) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .Z .X) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .X, .Z] [.Z, .A, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W26Cost] using (((of_abs bk1).scale (τ.o x z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x z) * eqk1 + (1) * eqs1

def walk_W28Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o y z : ℝ)| * (walk_W08Cost τ z y x) + |(1 : ℝ)| * (r1Cost τ z y)

theorem walk_W28 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W28Cost τ x y z) (W.L [x, y, 0, z, y, z]) (τ.R 0 x y * τ.o 0 z * τ.o y z) := by
  have k1 := walk_W08 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .Z) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .Z .Y) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .Y, .Z] [.Z, .A, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W28Cost] using (((of_abs bk1).scale (τ.o y z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o y z) * eqk1 + (1) * eqs1

def walk_W29Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 x : ℝ)| * (walk_W17Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 x)

theorem walk_W29 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W29Cost τ x y z) (W.L [x, y, 0, x, 0, y, z]) (τ.o 0 x * τ.o 0 y * τ.om y) := by
  have k1 := walk_W17 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .A .X) (by decide)) [.Y, .Z, .A] [.X, .Y, .A, .X, .A, .Y, .Z] [.X, .Y, .A, .Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W29Cost] using (((of_abs bk1).scale (τ.o 0 x)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 x) * eqk1 + (1) * eqs1

def walk_W31Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 y : ℝ)| * (walk_W18Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ y 0)

theorem walk_W31 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W31Cost τ x y z) (W.L [x, y, 0, y, 0, z, x]) (τ.o 0 x * τ.o 0 y * τ.om x) := by
  have k1 := walk_W18 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (v := .A) h (cover_e3 x y z hxyz (.r1 [.X] .Y .A) (by decide)) [.A, .Z, .X, .A] [.X, .Y, .A, .Y, .A, .Z, .X] [.X, .Y, .A, .Z, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W31Cost] using (((of_abs bk1).scale (τ.o 0 y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 y) * eqk1 + (1) * eqs1

def walk_W32Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 y : ℝ)| * (walk_W19Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ y 0)

theorem walk_W32 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W32Cost τ x y z) (W.L [x, y, 0, y, x, z, y]) (τ.o 0 y * τ.o x y * τ.om z) := by
  have k1 := walk_W19 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (v := .A) h (cover_e3 x y z hxyz (.r1 [.X] .Y .A) (by decide)) [.X, .Z, .Y, .A] [.X, .Y, .A, .Y, .X, .Z, .Y] [.X, .Y, .X, .Z, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W32Cost] using (((of_abs bk1).scale (τ.o 0 y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 y) * eqk1 + (1) * eqs1

def walk_W33Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_W14Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 z)

theorem walk_W33 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W33Cost τ x y z) (W.L [x, y, 0, z, 0, x, y]) (2 * τ.R 0 x y ^ 2 * τ.o 0 z - τ.o 0 x * τ.o 0 y * τ.o 0 z * τ.o x y) := by
  have k1 := walk_W14 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .A) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .A .Z) (by decide)) [.X, .Y, .A] [.X, .Y, .A, .Z, .A, .X, .Y] [.X, .Y, .A, .X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W33Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_W36Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x z : ℝ)| * (walk_W15Cost τ y z x) + |(1 : ℝ)| * (r1Cost τ z x)

theorem walk_W36 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W36Cost τ x y z) (W.L [x, y, 0, z, x, z, y]) (2 * τ.R 0 x y * τ.R 0 y z * τ.o x z - τ.o 0 y * τ.o x z * τ.om y) := by
  have k1 := walk_W15 h y z x (PL.ord hxyz .Y .Z .X rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y]) (q := .Z) (v := .X) h (cover_e3 x y z hxyz (.r1 [.Y] .Z .X) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .X, .Z, .Y] [.Y, .Z, .A, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W36Cost] using (((of_abs bk1).scale (τ.o x z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x z) * eqk1 + (1) * eqs1

def walk_W38Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o y z : ℝ)| * (walk_W18Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ z y)

theorem walk_W38 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W38Cost τ x y z) (W.L [x, y, 0, z, y, z, x]) (τ.o 0 x * τ.o y z * τ.om x) := by
  have k1 := walk_W18 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Z) (v := .Y) h (cover_e3 x y z hxyz (.r1 [.X] .Z .Y) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .Y, .Z, .X] [.X, .Y, .A, .Z, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W38Cost] using (((of_abs bk1).scale (τ.o y z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o y z) * eqk1 + (1) * eqs1

def walk_W21Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.om y : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W27Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_W21 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W21Cost τ x y z) (W.L [x, y, 0, x, y, z]) (2 * τ.R 0 x y * τ.om y - τ.R 0 y z * τ.o 0 x * τ.o x y) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W27 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .Z) (b := .Y) (c := .X) h (PL.ord hxyz .Z .Y .X rfl) [.Y, .X, .A] [.X, .Y, .A, .X, .Y, .Z] [.X, .Y, .A, .Z, .Y, .X] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W21Cost] using ((((of_abs bk1).scale (2 * τ.om y)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.om y) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W22Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.om z : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W24Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_W22 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W22Cost τ x y z) (W.L [x, y, 0, x, z, y]) (2 * τ.R 0 x y * τ.om z - τ.R x y z * τ.o 0 x * τ.o 0 y) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W24 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .Y) (b := .Z) (c := .X) h (PL.ord hxyz .Y .Z .X rfl) [.Y, .X, .A] [.X, .Y, .A, .X, .Z, .Y] [.X, .Y, .A, .Y, .Z, .X] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W22Cost] using ((((of_abs bk1).scale (2 * τ.om z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.om z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W25Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.om x : ℝ)| * (walk_W03Cost τ x y z) + |(-1 : ℝ)| * (walk_W23Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_W25 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W25Cost τ x y z) (W.L [x, y, 0, z, x, y]) (2 * τ.R 0 x y * τ.om x - τ.R 0 x z * τ.o 0 y * τ.o x y) := by
  have k1 := walk_W03 h x y z hxyz
  have k2 := walk_W23 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .Y) (b := .X) (c := .Z) h (PL.ord hxyz .Y .X .Z rfl) [.Y, .X, .A] [.X, .Y, .A, .Z, .X, .Y] [.X, .Y, .A, .Y, .X, .Z] [.X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W25Cost] using ((((of_abs bk1).scale (2 * τ.om x)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.om x) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W39Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_W21Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 z)

theorem walk_W39 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W39Cost τ x y z) (W.L [x, y, 0, z, 0, x, y, z]) (2 * τ.R 0 x y * τ.o 0 z * τ.om y - τ.R 0 y z * τ.o 0 x * τ.o 0 z * τ.o x y) := by
  have k1 := walk_W21 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .A) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .A .Z) (by decide)) [.X, .Y, .Z, .A] [.X, .Y, .A, .Z, .A, .X, .Y, .Z] [.X, .Y, .A, .X, .Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W39Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_W40Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_W22Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 z)

theorem walk_W40 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W40Cost τ x y z) (W.L [x, y, 0, z, 0, x, z, y]) (2 * τ.R 0 x y * τ.o 0 z * τ.om z - τ.R x y z * τ.o 0 x * τ.o 0 y * τ.o 0 z) := by
  have k1 := walk_W22 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .A) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .A .Z) (by decide)) [.X, .Z, .Y, .A] [.X, .Y, .A, .Z, .A, .X, .Z, .Y] [.X, .Y, .A, .X, .Z, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W40Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_W43Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_W25Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ 0 z)

theorem walk_W43 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W43Cost τ x y z) (W.L [x, y, 0, z, 0, z, x, y]) (2 * τ.R 0 x y * τ.o 0 z * τ.om x - τ.R 0 x z * τ.o 0 y * τ.o 0 z * τ.o x y) := by
  have k1 := walk_W25 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .A) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .A .Z) (by decide)) [.Z, .X, .Y, .A] [.X, .Y, .A, .Z, .A, .Z, .X, .Y] [.X, .Y, .A, .Z, .X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W43Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_W47Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o y z : ℝ)| * (walk_W25Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ z y)

theorem walk_W47 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W47Cost τ x y z) (W.L [x, y, 0, z, y, z, x, y]) (2 * τ.R 0 x y * τ.o y z * τ.om x - τ.R 0 x z * τ.o 0 y * τ.o x y * τ.o y z) := by
  have k1 := walk_W25 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y, .X]) (q := .Z) (v := .Y) h (cover_e3 x y z hxyz (.r1 [.Y, .X] .Z .Y) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .Y, .Z, .X, .Y] [.X, .Y, .A, .Z, .X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W47Cost] using (((of_abs bk1).scale (τ.o y z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o y z) * eqk1 + (1) * eqs1

def walk_W30Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x y : ℝ)| * (walk_W10Cost τ x y z) + |(-τ.o 0 x : ℝ)| * (walk_W20Cost τ x y z) + |(-1 : ℝ)| * (r1Cost τ 0 x) + |(1 : ℝ)| * (stepR2Cost τ x 0 y)

theorem walk_W30 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W30Cost τ x y z) (W.L [x, y, 0, x, z, y, x]) (τ.o 0 x * τ.o x y * τ.om z) := by
  have k1 := walk_W10 h x y z hxyz
  have k2 := walk_W20 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .A) (v := .X) h (cover_e3 x y z hxyz (.r1 [] .A .X) (by decide)) [.Y, .X, .Z, .Y, .X, .A] [.X, .A, .Y, .X, .Z, .Y, .X] [.X, .Y, .Z, .X, .Y] (by decide) (by decide)
  have s2 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .X) (s := .A) (m := .Y) h (cover_e3 x y z hxyz (.r2 [] .X .A .Y) (by decide)) [.Z, .Y, .X, .A] [.X, .A, .Y, .X, .Z, .Y, .X] [.X, .Y, .A, .X, .Z, .Y, .X] [.X, .Y, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  obtain ⟨es2, eqs2, bs2⟩ := Within.defect s2
  apply finish_defect (by simpa [walk_W30Cost] using (((((of_abs bk1).scale (2 * τ.R 0 x y)).add ((of_abs bk2).scale (-τ.o 0 x))).add ((of_abs bs1).scale (-1))).add ((of_abs bs2).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x y) * eqk1 + (-τ.o 0 x) * eqk2 + (-1) * eqs1 + (1) * eqs2

def walk_W37Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 y z : ℝ)| * (walk_W09Cost τ x y z) + |(-1 : ℝ)| * (walk_X01Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ y z 0)

theorem walk_W37 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W37Cost τ x y z) (W.L [x, y, 0, z, y, x, z]) (2 * τ.R 0 x y * τ.R x y z * τ.o 0 z + 2 * τ.R 0 x z * τ.R 0 y z * τ.o x y - τ.o 0 z * τ.o x y * τ.om z - 2 * τ.om x * τ.om y) := by
  have k1 := walk_W09 h x y z hxyz
  have k2 := walk_X01 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (s := .Z) (m := .A) h (cover_e3 x y z hxyz (.r2 [.X] .Y .Z .A) (by decide)) [.X, .Z, .A] [.X, .Y, .Z, .A, .Y, .X, .Z] [.X, .Y, .A, .Z, .Y, .X, .Z] [.X, .Y, .X, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W37Cost] using ((((of_abs bk1).scale (2 * τ.R 0 y z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 y z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W35Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R x y z : ℝ)| * (walk_W08Cost τ z y x) + |(-1 : ℝ)| * (walk_W37Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ z y x)

theorem walk_W35 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W35Cost τ x y z) (W.L [x, y, 0, z, x, y, z]) (-2 * τ.R 0 x z * τ.R 0 y z * τ.o x y + τ.o 0 z * τ.o x y * τ.om z + 2 * τ.om x * τ.om y) := by
  have k1 := walk_W08 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have k2 := walk_W37 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .Z) (s := .Y) (m := .X) h (cover_e3 x y z hxyz (.r2 [] .Z .Y .X) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .X, .Y, .Z] [.X, .Y, .A, .Z, .Y, .X, .Z] [.Z, .A, .Y, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W35Cost] using ((((of_abs bk1).scale (2 * τ.R x y z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R x y z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W45Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x z : ℝ)| * (walk_W15Cost τ y z x) + |(-1 : ℝ)| * (walk_W40Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ z x 0)

theorem walk_W45 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W45Cost τ x y z) (W.L [x, y, 0, z, x, 0, z, y]) (4 * τ.R 0 x y * τ.R 0 x z * τ.R 0 y z - 2 * τ.R 0 x y * τ.o 0 z * τ.om z - 2 * τ.R 0 x z * τ.o 0 y * τ.om y + τ.R x y z * τ.o 0 x * τ.o 0 y * τ.o 0 z) := by
  have k1 := walk_W15 h y z x (PL.ord hxyz .Y .Z .X rfl)
  have k2 := walk_W40 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.Y]) (q := .Z) (s := .X) (m := .A) h (cover_e3 x y z hxyz (.r2 [.Y] .Z .X .A) (by decide)) [.A, .Y, .X, .A] [.X, .Y, .A, .Z, .A, .X, .Z, .Y] [.X, .Y, .A, .Z, .X, .A, .Z, .Y] [.Y, .Z, .A, .Y, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_W45Cost] using ((((of_abs bk1).scale (2 * τ.R 0 x z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_W46Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R x y z : ℝ)| * (walk_W18Cost τ x y z) + |(-1 : ℝ)| * (3 / 2) + |(1 : ℝ)| * (stepR2Cost τ x z y)

theorem walk_W46 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_W46Cost τ x y z) (W.L [x, y, 0, z, x, y, z, x]) (-τ.R 0 y z * τ.o 0 x * τ.o x y * τ.o x z + 2 * τ.R x y z * τ.o 0 x * τ.om x) := by
  have k1 := walk_W18 h x y z hxyz
  have s1 := stepDWithin (x := x) (y := y) (z := z) (u := [.X, .Y]) (a := .A) (n := .Z) (r := [.X]) h (cover_e3 x y z hxyz (.delete [.X, .Y] .A .Z [.X]) (by decide)) [.X, .Y, .A, .Z, .X, .Z, .Y, .X] (by decide)
  have s2 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .X) (s := .Z) (m := .Y) h (cover_e3 x y z hxyz (.r2 [] .X .Z .Y) (by decide)) [.Z, .A, .Y, .X, .A] [.X, .Y, .A, .Z, .X, .Y, .Z, .X] [.X, .Y, .A, .Z, .X, .Z, .Y, .X] [.X, .Y, .A, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  obtain ⟨es2, eqs2, bs2⟩ := Within.defect s2
  apply finish_defect (by simpa [walk_W46Cost] using ((((of_abs bk1).scale (2 * τ.R x y z)).add ((of_abs bs1).scale (-1))).add ((of_abs bs2).scale (1))))
  walk_nf
  linear_combination (2 * τ.R x y z) * eqk1 + (-1) * eqs1 + (1) * eqs2

def walk_S01Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W03Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S01 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S01Cost τ x y z) (W.L [x, y, x, y]) (τ.R 0 x y * τ.o x y) := by
  have k1 := walk_W03 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Y] [.X, .Y, .X, .Y] [.X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S01Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S02Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W05Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S02 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S02Cost τ x y z) (W.L [x, y, x, y, z]) (τ.o x y * τ.om y) := by
  have k1 := walk_W05 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Y, .Z] [.X, .Y, .X, .Y, .Z] [.X, .Y, .Z] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S02Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S03Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S03 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S03Cost τ x y z) (W.L [x, y, x, y, z, x]) (τ.R x y z * τ.o 0 x * τ.o x y) := by
  have k1 := walk_W10 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Y, .Z, .X] [.X, .Y, .X, .Y, .Z, .X] [.X, .Y, .Z, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S03Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S04Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S04 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S04Cost τ x y z) (W.L [x, y, x, z, y, x]) (τ.R x y z * τ.o 0 x * τ.o x y) := by
  have k1 := walk_W10 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := []) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [] .X .Y) (by decide)) [.Z, .Y, .X] [.X, .Y, .X, .Z, .Y, .X] [.X, .Y, .Z, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S04Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S05Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o y z : ℝ)| * (walk_W04Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ y z)

theorem walk_S05 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S05Cost τ x y z) (W.L [x, y, z, y, x]) (τ.o 0 x * τ.o x y * τ.o y z) := by
  have k1 := walk_W04 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X] .Y .Z) (by decide)) [.X] [.X, .Y, .Z, .Y, .X] [.X, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S05Cost] using (((of_abs bk1).scale (τ.o y z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o y z) * eqk1 + (1) * eqs1

def walk_S06Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x z : ℝ)| * (walk_W09Cost τ y z x) + |(1 : ℝ)| * (r1Cost τ z x)

theorem walk_S06 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S06Cost τ x y z) (W.L [x, y, z, x, z, y]) (τ.R 0 x y * τ.o x z * τ.o y z) := by
  have k1 := walk_W09 h y z x (PL.ord hxyz .Y .Z .X rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y]) (q := .Z) (v := .X) h (cover_e3 x y z hxyz (.r1 [.Y] .Z .X) (by decide)) [.Y, .X] [.X, .Y, .Z, .X, .Z, .Y] [.Y, .Z, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S06Cost] using (((of_abs bk1).scale (τ.o x z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x z) * eqk1 + (1) * eqs1

def walk_S07Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o y z : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ y z)

theorem walk_S07 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S07Cost τ x y z) (W.L [x, y, z, y, z, x]) (τ.R x y z * τ.o 0 x * τ.o y z) := by
  have k1 := walk_W10 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.X] .Y .Z) (by decide)) [.Z, .X] [.X, .Y, .Z, .Y, .Z, .X] [.X, .Y, .Z, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S07Cost] using (((of_abs bk1).scale (τ.o y z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o y z) * eqk1 + (1) * eqs1

def walk_S08Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_W19Cost τ z x y) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S08 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S08Cost τ x y z) (W.L [x, y, z, x, y, x, z]) (τ.o x y * τ.o x z * τ.om y) := by
  have k1 := walk_W19 h z x y (PL.ord hxyz .Z .X .Y rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Z]) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [.Z] .X .Y) (by decide)) [.Z, .Y, .X] [.X, .Y, .Z, .X, .Y, .X, .Z] [.Z, .X, .Z, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S08Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S09Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x z : ℝ)| * (walk_W20Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x z)

theorem walk_S09 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S09Cost τ x y z) (W.L [x, y, z, x, z, x, y]) (2 * τ.R 0 x y * τ.R x y z * τ.o x z - τ.o x y * τ.o x z * τ.om z) := by
  have k1 := walk_W20 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y]) (q := .X) (v := .Z) h (cover_e3 x y z hxyz (.r1 [.Y] .X .Z) (by decide)) [.Z, .Y, .X] [.X, .Y, .Z, .X, .Z, .X, .Y] [.X, .Y, .Z, .X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S09Cost] using (((of_abs bk1).scale (τ.o x z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x z) * eqk1 + (1) * eqs1

def walk_S10Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_W20Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ z 0)

theorem walk_S10 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S10Cost τ x y z) (W.L [x, y, z, 0, z, x, y]) (2 * τ.R 0 x y * τ.R x y z * τ.o 0 z - τ.o 0 z * τ.o x y * τ.om z) := by
  have k1 := walk_W20 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .Z) (v := .A) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .Z .A) (by decide)) [.X, .Y] [.X, .Y, .Z, .A, .Z, .X, .Y] [.X, .Y, .Z, .X, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S10Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_S11Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_S05Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ z 0)

theorem walk_S11 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S11Cost τ x y z) (W.L [x, y, z, 0, z, y, x]) (τ.o 0 x * τ.o 0 z * τ.o x y * τ.o y z) := by
  have k1 := walk_S05 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .Z) (v := .A) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .Z .A) (by decide)) [.Y, .X] [.X, .Y, .Z, .A, .Z, .Y, .X] [.X, .Y, .Z, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S11Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_S12Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o 0 z : ℝ)| * (walk_S06Cost τ z x y) + |(1 : ℝ)| * (r1Cost τ z 0)

theorem walk_S12 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S12Cost τ x y z) (W.L [x, y, z, 0, z, y, x, z]) (τ.R 0 x z * τ.o 0 z * τ.o x y * τ.o y z) := by
  have k1 := walk_S06 h z x y (PL.ord hxyz .Z .X .Y rfl)
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .Z) (v := .A) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .Z .A) (by decide)) [.Y, .X, .Z] [.X, .Y, .Z, .A, .Z, .Y, .X, .Z] [.Z, .X, .Y, .Z, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S12Cost] using (((of_abs bk1).scale (τ.o 0 z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o 0 z) * eqk1 + (1) * eqs1

def walk_S13Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x z : ℝ)| * (walk_S05Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ z x)

theorem walk_S13 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S13Cost τ x y z) (W.L [x, y, z, x, z, y, x]) (τ.o 0 x * τ.o x y * τ.o x z * τ.o y z) := by
  have k1 := walk_S05 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.X, .Y]) (q := .Z) (v := .X) h (cover_e3 x y z hxyz (.r1 [.X, .Y] .Z .X) (by decide)) [.Y, .X] [.X, .Y, .Z, .X, .Z, .Y, .X] [.X, .Y, .Z, .Y, .X] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S13Cost] using (((of_abs bk1).scale (τ.o x z)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x z) * eqk1 + (1) * eqs1

def walk_S14Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(τ.o x y : ℝ)| * (walk_S06Cost τ x y z) + |(1 : ℝ)| * (r1Cost τ x y)

theorem walk_S14 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S14Cost τ x y z) (W.L [x, y, z, x, y, x, z, y]) (τ.R 0 x y * τ.o x y * τ.o x z * τ.o y z) := by
  have k1 := walk_S06 h x y z hxyz
  have s1 := stepR1Within (x := x) (y := y) (z := z) (t := [.Y, .Z]) (q := .X) (v := .Y) h (cover_e3 x y z hxyz (.r1 [.Y, .Z] .X .Y) (by decide)) [.Z, .Y, .X] [.X, .Y, .Z, .X, .Y, .X, .Z, .Y] [.X, .Y, .Z, .X, .Z, .Y] (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S14Cost] using (((of_abs bk1).scale (τ.o x y)).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (τ.o x y) * eqk1 + (1) * eqs1

def walk_S15Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 x y : ℝ)| * (walk_W20Cost τ y z x) + |(-1 : ℝ)| * (walk_W46Cost τ y x z) + |(1 : ℝ)| * (stepR2Cost τ 0 y x)

theorem walk_S15 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S15Cost τ x y z) (W.L [x, y, 0, z, y, x, z, y]) (4 * τ.R 0 x y * τ.R 0 y z * τ.R x y z - 2 * τ.R 0 x y * τ.o y z * τ.om x + τ.R 0 x z * τ.o 0 y * τ.o x y * τ.o y z - 2 * τ.R x y z * τ.o 0 y * τ.om y) := by
  have k1 := walk_W20 h y z x (PL.ord hxyz .Y .Z .X rfl)
  have k2 := walk_W46 h y x z (PL.ord hxyz .Y .X .Z rfl)
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .A) (s := .Y) (m := .X) h (cover_e3 x y z hxyz (.r2 [] .A .Y .X) (by decide)) [.Z, .Y, .X, .Z, .Y] [.Y, .X, .A, .Z, .Y, .X, .Z, .Y] [.X, .Y, .A, .Z, .Y, .X, .Z, .Y] [.Y, .Z, .X, .Y, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S15Cost] using ((((of_abs bk1).scale (2 * τ.R 0 x y)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 x y) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_S16Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S06Cost τ x z y) + |(2 * τ.R x y z : ℝ)| * (walk_W05Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ x y z)

theorem walk_S16 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S16Cost τ x y z) (W.L [x, y, z, x, y, z]) (-τ.R 0 x z * τ.o x y * τ.o y z + 2 * τ.R x y z * τ.om y) := by
  have k1 := walk_S06 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have k2 := walk_W05 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .X) (s := .Y) (m := .Z) h (cover_e3 x y z hxyz (.r2 [] .X .Y .Z) (by decide)) [.Y, .Z] [.X, .Y, .Z, .X, .Y, .Z] [.X, .Z, .Y, .X, .Y, .Z] [.X, .Y, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S16Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.R x y z))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.R x y z) * eqk2 + (1) * eqs1

def walk_S17Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S13Cost τ x z y) + |(2 * τ.R x y z : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ x y z)

theorem walk_S17 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S17Cost τ x y z) (W.L [x, y, z, x, y, z, x]) (2 * τ.R x y z ^ 2 * τ.o 0 x - τ.o 0 x * τ.o x y * τ.o x z * τ.o y z) := by
  have k1 := walk_S13 h x z y (PL.ord hxyz .X .Z .Y rfl)
  have k2 := walk_W10 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .X) (s := .Y) (m := .Z) h (cover_e3 x y z hxyz (.r2 [] .X .Y .Z) (by decide)) [.Y, .Z, .X] [.X, .Y, .Z, .X, .Y, .Z, .X] [.X, .Z, .Y, .X, .Y, .Z, .X] [.X, .Y, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S17Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.R x y z))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.R x y z) * eqk2 + (1) * eqs1

def walk_S18Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S12Cost τ x y z) + |(2 * τ.R x y z : ℝ)| * (walk_W11Cost τ z y x) + |(1 : ℝ)| * (stepR2Cost τ z y x)

theorem walk_S18 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S18Cost τ x y z) (W.L [x, y, z, 0, z, x, y, z]) (-τ.R 0 x z * τ.o 0 z * τ.o x y * τ.o y z + 2 * τ.R x y z * τ.o 0 z * τ.om y) := by
  have k1 := walk_S12 h x y z hxyz
  have k2 := walk_W11 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := []) (q := .Z) (s := .Y) (m := .X) h (cover_e3 x y z hxyz (.r2 [] .Z .Y .X) (by decide)) [.A, .Z, .Y, .X] [.X, .Y, .Z, .A, .Z, .X, .Y, .Z] [.X, .Y, .Z, .A, .Z, .Y, .X, .Z] [.Z, .A, .Z, .Y, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S18Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.R x y z))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.R x y z) * eqk2 + (1) * eqs1

def walk_S19Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 y z : ℝ)| * (walk_W10Cost τ x y z) + |(-1 : ℝ)| * (walk_W38Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ y 0 z)

theorem walk_S19 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S19Cost τ x y z) (W.L [x, y, z, 0, y, z, x]) (2 * τ.R 0 y z * τ.R x y z * τ.o 0 x - τ.o 0 x * τ.o y z * τ.om x) := by
  have k1 := walk_W10 h x y z hxyz
  have k2 := walk_W38 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (s := .A) (m := .Z) h (cover_e3 x y z hxyz (.r2 [.X] .Y .A .Z) (by decide)) [.Z, .X] [.X, .Y, .A, .Z, .Y, .Z, .X] [.X, .Y, .Z, .A, .Y, .Z, .X] [.X, .Y, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S19Cost] using ((((of_abs bk1).scale (2 * τ.R 0 y z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 y z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_S20Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S15Cost τ x y z) + |(2 * τ.R 0 y z : ℝ)| * (walk_W19Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ y 0 z)

theorem walk_S20 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S20Cost τ x y z) (W.L [x, y, z, 0, y, x, z, y]) (-4 * τ.R 0 x y * τ.R 0 y z * τ.R x y z + 2 * τ.R 0 x y * τ.o y z * τ.om x - τ.R 0 x z * τ.o 0 y * τ.o x y * τ.o y z + 2 * τ.R 0 y z * τ.o x y * τ.om z + 2 * τ.R x y z * τ.o 0 y * τ.om y) := by
  have k1 := walk_S15 h x y z hxyz
  have k2 := walk_W19 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (s := .A) (m := .Z) h (cover_e3 x y z hxyz (.r2 [.X] .Y .A .Z) (by decide)) [.X, .Z, .Y] [.X, .Y, .A, .Z, .Y, .X, .Z, .Y] [.X, .Y, .Z, .A, .Y, .X, .Z, .Y] [.X, .Y, .X, .Z, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S20Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.R 0 y z))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.R 0 y z) * eqk2 + (1) * eqs1

def walk_S21Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(2 * τ.R 0 y z : ℝ)| * (walk_W20Cost τ x y z) + |(-1 : ℝ)| * (walk_W47Cost τ x y z) + |(1 : ℝ)| * (stepR2Cost τ y 0 z)

theorem walk_S21 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S21Cost τ x y z) (W.L [x, y, z, 0, y, z, x, y]) (4 * τ.R 0 x y * τ.R 0 y z * τ.R x y z - 2 * τ.R 0 x y * τ.o y z * τ.om x + τ.R 0 x z * τ.o 0 y * τ.o x y * τ.o y z - 2 * τ.R 0 y z * τ.o x y * τ.om z) := by
  have k1 := walk_W20 h x y z hxyz
  have k2 := walk_W47 h x y z hxyz
  have s1 := stepR2Within (x := x) (y := y) (z := z) (t := [.X]) (q := .Y) (s := .A) (m := .Z) h (cover_e3 x y z hxyz (.r2 [.X] .Y .A .Z) (by decide)) [.Z, .X, .Y] [.X, .Y, .A, .Z, .Y, .Z, .X, .Y] [.X, .Y, .Z, .A, .Y, .Z, .X, .Y] [.X, .Y, .Z, .X, .Y] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S21Cost] using ((((of_abs bk1).scale (2 * τ.R 0 y z)).add ((of_abs bk2).scale (-1))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (2 * τ.R 0 y z) * eqk1 + (-1) * eqk2 + (1) * eqs1

def walk_S22Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S11Cost τ z y x) + |(2 * τ.om y : ℝ)| * (walk_W05Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_S22 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S22Cost τ x y z) (W.L [x, y, z, 0, x, y, z]) (-τ.o 0 x * τ.o 0 z * τ.o x y * τ.o y z + 2 * τ.om y ^ 2) := by
  have k1 := walk_S11 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have k2 := walk_W05 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .X) (b := .Y) (c := .Z) h (PL.ord hxyz .X .Y .Z rfl) [.X, .Y, .Z] [.X, .Y, .Z, .A, .X, .Y, .Z] [.Z, .Y, .X, .A, .X, .Y, .Z] [.X, .Y, .Z] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S22Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.om y))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.om y) * eqk2 + (1) * eqs1

def walk_S23Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S12Cost τ z y x) + |(2 * τ.om y : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_S23 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S23Cost τ x y z) (W.L [x, y, z, 0, x, y, z, x]) (-τ.R 0 x z * τ.o 0 x * τ.o x y * τ.o y z + 2 * τ.R x y z * τ.o 0 x * τ.om y) := by
  have k1 := walk_S12 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have k2 := walk_W10 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .X) (b := .Y) (c := .Z) h (PL.ord hxyz .X .Y .Z rfl) [.X, .Y, .Z, .X] [.X, .Y, .Z, .A, .X, .Y, .Z, .X] [.Z, .Y, .X, .A, .X, .Y, .Z, .X] [.X, .Y, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S23Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.om y))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.om y) * eqk2 + (1) * eqs1

def walk_S24Cost (τ : TraceData) (x y z : Letter) : ℝ :=
  |(-1 : ℝ)| * (walk_S18Cost τ z y x) + |(2 * τ.om y : ℝ)| * (walk_W10Cost τ x y z) + |(1 : ℝ)| * (r3Cost τ)

theorem walk_S24 (h : ShortTableInput W τ ε) (x y z : Letter) (hxyz : IsOrderingBCD x y z) :
    Within (Real.sqrt ε) (walk_S24Cost τ x y z) (W.L [x, y, z, 0, x, z, y, x]) (τ.R 0 x z * τ.o 0 x * τ.o x y * τ.o y z) := by
  have k1 := walk_S18 h z y x (PL.ord hxyz .Z .Y .X rfl)
  have k2 := walk_W10 h x y z hxyz
  have s1 := stepL2Within (x := x) (y := y) (z := z) (a := .X) (b := .Y) (c := .Z) h (PL.ord hxyz .X .Y .Z rfl) [.X, .Z, .Y, .X] [.X, .Y, .Z, .A, .X, .Z, .Y, .X] [.Z, .Y, .X, .A, .X, .Z, .Y, .X] [.X, .Y, .Z, .X] (by decide) (by decide) (by decide)
  obtain ⟨ek1, eqk1, bk1⟩ := Within.defect k1
  obtain ⟨ek2, eqk2, bk2⟩ := Within.defect k2
  obtain ⟨es1, eqs1, bs1⟩ := Within.defect s1
  apply finish_defect (by simpa [walk_S24Cost] using ((((of_abs bk1).scale (-1)).add ((of_abs bk2).scale (2 * τ.om y))).add ((of_abs bs1).scale (1))))
  walk_nf
  linear_combination (-1) * eqk1 + (2 * τ.om y) * eqk2 + (1) * eqs1

/-- Sum of the budgets of all finite reductions and all label assignments. -/
def caseCost (τ : TraceData) (x y z : Letter) : Fin 72 → ℝ :=
  ![walk_W01Cost τ x y z,
    walk_W02Cost τ x y z,
    walk_W03Cost τ x y z,
    walk_W04Cost τ x y z,
    walk_W05Cost τ x y z,
    walk_W10Cost τ x y z,
    walk_W16Cost τ x y z,
    walk_W34Cost τ x y z,
    walk_W23Cost τ x y z,
    walk_W24Cost τ x y z,
    walk_W27Cost τ x y z,
    walk_W41Cost τ x y z,
    walk_W42Cost τ x y z,
    walk_W44Cost τ x y z,
    walk_W06Cost τ x y z,
    walk_W07Cost τ x y z,
    walk_W08Cost τ x y z,
    walk_W11Cost τ x y z,
    walk_W12Cost τ x y z,
    walk_W13Cost τ x y z,
    walk_W09Cost τ x y z,
    walk_W19Cost τ x y z,
    walk_W14Cost τ x y z,
    walk_W15Cost τ x y z,
    walk_W18Cost τ x y z,
    walk_W20Cost τ x y z,
    walk_X01Cost τ x y z,
    walk_W17Cost τ x y z,
    walk_W26Cost τ x y z,
    walk_W28Cost τ x y z,
    walk_W29Cost τ x y z,
    walk_W31Cost τ x y z,
    walk_W32Cost τ x y z,
    walk_W33Cost τ x y z,
    walk_W36Cost τ x y z,
    walk_W38Cost τ x y z,
    walk_W21Cost τ x y z,
    walk_W22Cost τ x y z,
    walk_W25Cost τ x y z,
    walk_W39Cost τ x y z,
    walk_W40Cost τ x y z,
    walk_W43Cost τ x y z,
    walk_W47Cost τ x y z,
    walk_W30Cost τ x y z,
    walk_W37Cost τ x y z,
    walk_W35Cost τ x y z,
    walk_W45Cost τ x y z,
    walk_W46Cost τ x y z,
    walk_S01Cost τ x y z,
    walk_S02Cost τ x y z,
    walk_S03Cost τ x y z,
    walk_S04Cost τ x y z,
    walk_S05Cost τ x y z,
    walk_S06Cost τ x y z,
    walk_S07Cost τ x y z,
    walk_S08Cost τ x y z,
    walk_S09Cost τ x y z,
    walk_S10Cost τ x y z,
    walk_S11Cost τ x y z,
    walk_S12Cost τ x y z,
    walk_S13Cost τ x y z,
    walk_S14Cost τ x y z,
    walk_S15Cost τ x y z,
    walk_S16Cost τ x y z,
    walk_S17Cost τ x y z,
    walk_S18Cost τ x y z,
    walk_S19Cost τ x y z,
    walk_S20Cost τ x y z,
    walk_S21Cost τ x y z,
    walk_S22Cost τ x y z,
    walk_S23Cost τ x y z,
    walk_S24Cost τ x y z]

/-- One budget for all Gram entries of the 28 histories. -/
def gramCost (τ : TraceData) : ℝ :=
  ∑ x : Letter, ∑ y : Letter, ∑ z : Letter, ∑ k : Fin 72, |caseCost τ x y z k|

theorem gramCost_nonneg (τ : TraceData) : 0 ≤ gramCost τ := by
  unfold gramCost
  positivity

theorem caseCost_le (τ : TraceData) (x y z : Letter) (k : Fin 72) :
    caseCost τ x y z k ≤ gramCost τ := by
  unfold gramCost
  exact (le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (caseCost τ x y z i)) (Finset.mem_univ k)).trans
    ((Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg (caseCost τ x y j i))) (Finset.mem_univ z)).trans
    ((Finset.single_le_sum (fun q _ => Finset.sum_nonneg (fun j _ =>
      Finset.sum_nonneg (fun i _ => abs_nonneg (caseCost τ x q j i)))) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (fun p _ => Finset.sum_nonneg (fun q _ =>
      Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => abs_nonneg (caseCost τ p q j i))))) (Finset.mem_univ x)))))

end AlbertSequential.LengthSeven.LemmaA.WalkTolerance
