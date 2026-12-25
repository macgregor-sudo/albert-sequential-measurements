/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OctonionicWalkComparison
public import OctonionicHolonomies
public import LengthSeven.NativeBinding
import Mathlib.Tactic.Module

/-! Native trace data of the affine octonionic chart. -/
@[expose] public section
noncomputable section
namespace AlbertSequential.OctonionicWalkComparison

open LengthSeven MatchingModels

/-- Remove the first (real) coordinate of each homogeneous column. -/
def affineChart (B B₁ C C₁ C₂ C₃ D : ℝ) (X Y : Octonion) : Chart where
  b := B₁ / B
  c := C⁻¹ • (octonionScalar C₁ + C₂ • octI)
  t := C₃ / C
  x := D⁻¹ • X
  y := D⁻¹ • Y

private theorem affine_edges (B B₁ C C₁ C₂ C₃ D : ℝ) (X Y : Octonion)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) :
    let z := octonionScalar C₁ + C₂ • octI
    let d := affineChart B B₁ C C₁ C₂ C₃ D X Y
    octonionScalar (B*C) + B₁ • z = (B*C) • d.edges 0 ∧
    octonionScalar (B*D) + B₁ • X = (B*D) • octonionConj (d.edges 2) ∧
    octonionScalar (C*D) + octonionMul (octonionConj z) X + C₃ • Y = (C*D) • d.edges 1 := by
  let z := octonionScalar C₁ + C₂ • octI
  have hb : (B*C) * (B₁/B * C⁻¹) = B₁ := by field_simp
  have hd : (B*D) * (B₁/B * D⁻¹) = B₁ := by field_simp
  have hc : (C*D) * (C⁻¹ * D⁻¹) = 1 := by field_simp
  have ht : (C*D) * (C₃/C * D⁻¹) = C₃ := by field_simp
  constructor
  · change _ = (B*C) • (octOne + (B₁/B) • (C⁻¹ • z))
    conv_rhs => rw [smul_add, smul_smul (B₁/B), smul_smul, hb]
    rw [octonionScalar_eq_smul (B*C)]
    rfl
  constructor
  · change _ = (B*D) • octonionConj (octOne + (B₁/B) • octonionConj (D⁻¹ • X))
    conv_rhs => rw [octonionConj_add, octonionConj_one, octonionConj_smul, octonionConj_conj,
      smul_add, smul_smul (B₁/B), smul_smul, hd]
    rw [octonionScalar_eq_smul (B*D)]
    rfl
  · change _ = (C*D) • (octOne + octonionMul (octonionConj (C⁻¹ • z)) (D⁻¹ • X) +
      (C₃/C) • (D⁻¹ • Y))
    conv_rhs => rw [octonionConj_smul, octonionMul_smul_left, octonionMul_smul_right,
      smul_add, smul_add, smul_smul (C₃/C), smul_smul C⁻¹, smul_smul, smul_smul,
      hc, ht, one_smul]
    rw [octonionScalar_eq_smul (C*D)]
    rfl

private theorem norm_scalar (r : ℝ) : octNormSq (octonionScalar r) = r^2 := by
  simp [octNormSq, octDot, octonionReal, octonionConj, octonionMul, octonionScalar, pow_two]

private theorem affine_masses (B B₁ C C₁ C₂ C₃ D : ℝ) (X Y : Octonion)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hp : ∀ i, IsAtom (sparseFourConfigOct B B₁ C C₁ C₂ C₃ D X Y i)) :
    let d := affineChart B B₁ C C₁ C₂ C₃ D X Y
    (d.mass 1)⁻¹ = B^2 ∧ (d.mass 2)⁻¹ = C^2 ∧ (d.mass 3)⁻¹ = D^2 := by
  let z := octonionScalar C₁ + C₂ • octI
  have h₁ := (hp 1).2
  have h₂ := (hp 2).2
  have h₃ := (hp 3).2
  simp [albertTrace, sparseFourConfigOct, octDyad, Fin.sum_univ_three, norm_scalar,
    (octNormSq_eq_zero 0).2 rfl] at h₁ h₂ h₃
  constructor
  · change (1 + (B₁/B)^2)⁻¹ = _
    apply inv_eq_of_mul_eq_one_right
    field_simp
    nlinarith
  constructor
  · change (1 + octNormSq (C⁻¹ • z) + (C₃/C)^2)⁻¹ = _
    rw [octNormSq_smul]
    apply inv_eq_of_mul_eq_one_right
    field_simp
    dsimp [z]
    nlinarith
  · change (1 + octNormSq (D⁻¹ • X) + octNormSq (D⁻¹ • Y))⁻¹ = _
    rw [octNormSq_smul, octNormSq_smul]
    apply inv_eq_of_mul_eq_one_right
    field_simp
    nlinarith

private theorem traceData_ext (s t : TraceData) (ho : s.o = t.o) (hr : s.R = t.R)
    (hw : s.om = t.om) : s = t := by
  cases s; cases t; cases ho; cases hr; cases hw; rfl

private theorem traces_transport (g : NativeAlbertAutomorphism) (q : Fin 4 → Albert) :
    nativeTraceData (fun i => g.linearEquiv (q i)) = nativeTraceData q := by
  apply traceData_ext
  · funext i j
    exact g.map_tracePairing _ _
  · funext i j k
    change tracePairing (jordanMul (g.linearEquiv (q i)) (g.linearEquiv (q j))) (g.linearEquiv (q k)) = tracePairing (jordanMul (q i) (q j)) (q k)
    rw [← g.preserves_product, g.map_tracePairing]
  · funext i
    fin_cases i <;> simp [nativeTraceData, fpOmega1, fpOmega2, fpOmega3, fpDoublePair1, fpDoublePair2,
      fpDoublePair3, ← g.preserves_product, g.map_tracePairing]

private theorem sym_triangles (u v : TraceData)
    (h : ∀ i j k : Fin 4, i < j → j < k → u.R i j k = v.R i j k)
    (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    u.R i j k = v.R i j k := by
  rcases lt_or_gt_of_ne hij with ij | ji
  · rcases lt_or_gt_of_ne hjk with jk | kj
    · exact h i j k ij jk
    · rw [u.R_symm23 i j k, v.R_symm23 i j k]
      rcases lt_or_gt_of_ne hik with ik | ki
      · exact h i k j ik kj
      · rw [u.R_symm12 i k j, v.R_symm12 i k j]
        exact h k i j ki ij
  · rw [u.R_symm12 i j k, v.R_symm12 i j k]
    rcases lt_or_gt_of_ne hik with ik | ki
    · exact h j i k ji ik
    · rw [u.R_symm23 j i k, v.R_symm23 j i k]
      rcases lt_or_gt_of_ne hjk with jk | kj
      · exact h j k i jk ki
      · rw [u.R_symm12 j k i, v.R_symm12 j k i]
        exact h k j i kj ji

private theorem re_conj_conj (a b : Octonion) :
    octonionReal (octonionMul (octonionConj a) (octonionConj b)) =
      octonionReal (octonionMul a b) := by
  rw [← octonionConj_mul, octonionReal_conj, octonionReal_mul_comm]

private theorem affine_traces (B B₁ C C₁ C₂ C₃ D : ℝ) (X Y : Octonion)
    (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0)
    (hp : ∀ i, IsAtom (sparseFourConfigOct B B₁ C C₁ C₂ C₃ D X Y i)) :
    let p := sparseFourConfigOct B B₁ C C₁ C₂ C₃ D X Y
    let d := affineChart B B₁ C C₁ C₂ C₃ D X Y
    (∀ i j, i ≠ j → d.traces.o i j = (nativeTraceData p).o i j) ∧
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d.traces.R i j k = (nativeTraceData p).R i j k) ∧
    (∀ i, i ≠ 0 → d.traces.om i = (nativeTraceData p).om i) := by
  intro p d
  obtain ⟨m₁,m₂,m₃⟩ := affine_masses B B₁ C C₁ C₂ C₃ D X Y hB hC hD hp
  change (d.mass 1)⁻¹ = _ at m₁
  change (d.mass 2)⁻¹ = _ at m₂
  change (d.mass 3)⁻¹ = _ at m₃
  obtain ⟨e₁,e₂,e₃⟩ := affine_edges B B₁ C C₁ C₂ C₃ D X Y hB hC hD
  obtain ⟨o01,o02,o03,o12,o13,o23,r012,r013,r023,r123,w1,w2,w3⟩ :=
    sparseFourConfigOct_traces B B₁ C C₁ C₂ C₃ D X Y
  simp only [e₁,e₂,e₃, octNormSq_smul, octNormSq_conj, octonionReal_smul, octonionConj_smul,
    octonionConj_conj, octonionMul_smul_left, octonionMul_smul_right, octonionReal_conj] at o12 o13 o23 r012 r013 r023 r123 w1 w2 w3
  constructor
  · have H (i j : Fin 4) (hij : i < j) : d.traces.o i j = (nativeTraceData p).o i j := by
      have cases' : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
          (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by revert i j; decide
      rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      all_goals change d.overlap _ _ = fpOverlap _ _ _
      all_goals simp [Chart.overlap, Chart.edgeWeight, m₁,m₂,m₃, p, o01,o02,o03,o12,o13,o23]
      all_goals ring
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact H i j h
    · rw [d.traces.o_symm, (nativeTraceData p).o_symm]
      exact H j i h
  constructor
  · apply sym_triangles
    intro i j k hij hjk
    have cases' : (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=1 ∧ k=3) ∨
        (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=2 ∧ k=3) := by revert i j k; decide
    rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    all_goals change d.triangle _ _ _ = fpTriangle _ _ _ _
    all_goals simp [Chart.triangle,Chart.tripleReal,Chart.raw,Chart.oriented,m₁,m₂,m₃,p,
      r012,r013,r023,r123,octonionMul_one_left,octonionMul_one_right,octonionReal_conj]
    all_goals ring
  · intro i hi
    fin_cases i <;> try contradiction
    all_goals simp [Chart.traces,nativeTraceData,Chart.turn,Chart.raw,Chart.oriented,m₁,m₂,m₃,
      p,w1,w2,w3,re_conj_conj]
    all_goals ring

private theorem affine_ghost (B B₁ C C₁ C₂ C₃ D : ℝ) (X Y : Octonion)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    let p := sparseFourConfigOct B B₁ C C₁ C₂ C₃ D X Y
    let d := affineChart B B₁ C C₁ C₂ C₃ D X Y
    octNormSq d.ghost = ((fpOverlap p 0 1)⁻¹ * (fpOverlap p 0 2)⁻¹ * (fpOverlap p 0 3)⁻¹)^3 *
      fourPointInvariant p := by
  intro p d
  let z := octonionScalar C₁ + C₂ • octI
  let g₁ := octonionScalar (B*C) + B₁ • z
  let g₂ := octonionScalar (B*D) + B₁ • X
  let g₃ := octonionScalar (C*D) + octonionMul (octonionConj z) X + C₃ • Y
  have htr := sparseFourConfigOct_traces B B₁ C C₁ C₂ C₃ D X Y
  rcases htr with ⟨ho01, ho02, ho03, ho12, ho13, ho23, hR012, hR013, hR023, hR123, hω1, hω2, hω3⟩
  have hfp : fourPointInvariant p =
      B ^ 2 * C ^ 2 * D ^ 2 *
        ((fpGramMatrixPoly (octNormSq g₁) (octNormSq g₂) (octNormSq g₃)
          (octonionReal g₁) (octonionReal g₂) (octonionReal g₃)
          (octonionReal (octonionMul g₁ (octonionConj g₂)))
          (octonionReal (octonionMul g₁ g₃))
          (octonionReal (octonionMul g₂ (octonionConj g₃)))).det -
         (fpGramTriplePoly (octonionReal g₁) (octonionReal g₂) (octonionReal g₃)
          (octonionReal (octonionMul g₁ (octonionConj g₂)))
          (octonionReal (octonionMul g₁ g₃))
          (octonionReal (octonionMul g₂ (octonionConj g₃)))
          (octonionReal (octonionMul (octonionMul g₁ g₃) (octonionConj g₂)))) ^ 2) := by
    rw [fourPointOmegaPoly_det_poly B C D]
    unfold fourPointInvariant
    rw [ho01, ho02, ho03, ho12, ho13, ho23, hR012, hR013, hR023, hR123, hω1, hω2, hω3]
  have hG_eq := fpGramMatrixPoly_eq_octonion_gram g₁ g₂ g₃
  have hs_eq := fpGramTriplePoly_eq_octonion_cross g₁ g₂ g₃
  rw [hG_eq, hs_eq, harvey_lawson_132 g₁ g₂ g₃] at hfp
  obtain ⟨e₁,e₂,e₃⟩ := affine_edges B B₁ C C₁ C₂ C₃ D X Y hB.ne' hC.ne' hD.ne'
  change g₁ = (B*C) • d.edges 0 at e₁
  change g₂ = (B*D) • octonionConj (d.edges 2) at e₂
  change g₃ = (C*D) • d.edges 1 at e₃
  have fac : octNormSq (octAssociator g₁ g₃ (octonionConj g₂)) =
      (B*C)^2 * (C*D)^2 * (B*D)^2 * (4 * octNormSq d.ghost) := by
    rw [e₁,e₂,e₃,octonionConj_smul,octonionConj_conj]
    simp only [Chart.ghost,octAssociator_smul_left,octAssociator_smul_mid,
      octAssociator_smul_right,octNormSq_smul]
    ring
  have hcj : octNormSq (octAssociator g₁ g₃ (octonionConj g₂)) =
      octNormSq (octAssociator g₁ g₃ g₂) := by
    rw [octConj_eq_two_real_sub,octAssociator_sub_right,octAssociator_smul_right,
      octOne_eq_scalar,octAssociator_scalar_right,smul_zero,zero_sub,octNormSq_neg]
  rw [hcj] at fac
  rw [hfp, fac, ho01, ho02, ho03]
  field_simp [hB.ne', hC.ne', hD.ne']

/-- Every generating quadruple admits a chart with the prescribed independent traces
and a nonzero reflection normal. -/
theorem exists_chart_native_traces_with_ghost (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i))
    (hA : 0 < fourPointInvariant q) :
    ∃ d : Chart, octNormSq d.ghost = ((fpOverlap q 0 1)⁻¹ * (fpOverlap q 0 2)⁻¹ * (fpOverlap q 0 3)⁻¹)^3 * fourPointInvariant q ∧
      (∀ i j, i ≠ j → d.traces.o i j = (nativeTraceData q).o i j) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d.traces.R i j k = (nativeTraceData q).R i j k) ∧
      (∀ i, i ≠ 0 → d.traces.om i = (nativeTraceData q).om i) := by
  obtain ⟨g,B,B₁,C,C₁,C₂,C₃,D,X,Y,_,_,_,_,_,_,_,_,H⟩ := lemma_A_normal_general q hq
  obtain ⟨hB,_,hC,_,_,hD,_,_,_,_,_,_,_,hcfg,_⟩ := H
  let p := sparseFourConfigOct B B₁ C C₁ C₂ C₃ D X Y
  change (fun i => g.linearEquiv (q i)) = p at hcfg
  have hp (i) : IsAtom (p i) := by rw [← hcfg]; exact g.map_isAtom (hq i)
  have hτ : nativeTraceData p = nativeTraceData q := hcfg ▸ traces_transport g q
  have hA' : fourPointInvariant p = fourPointInvariant q := hcfg ▸ fourPointInvariant_automorphism_invariant g q
  have hop (i j) : fpOverlap p i j = fpOverlap q i j := congrArg (fun τ : TraceData => τ.o i j) hτ
  have ho (i j : Fin 4) (hn : i ≠ j) : 0 < fpOverlap p i j := by
    rw [hop]; exact (overlap_bounds_of_fourPoint_pos q hq hA i j hn).1
  obtain ⟨o1,o2,o3,_⟩ := sparseFourConfigOct_traces B B₁ C C₁ C₂ C₃ D X Y
  have posB : 0 < B := by
    have t : 0 < B^2 := o1 ▸ ho 0 1 (by decide)
    exact lt_of_le_of_ne hB (by intro he; simp [← he] at t)
  have posC : 0 < C := by
    have t : 0 < C^2 := o2 ▸ ho 0 2 (by decide)
    exact lt_of_le_of_ne hC (by intro he; simp [← he] at t)
  have posD : 0 < D := by
    have t : 0 < D^2 := o3 ▸ ho 0 3 (by decide)
    exact lt_of_le_of_ne hD (by intro he; simp [← he] at t)
  refine ⟨affineChart B B₁ C C₁ C₂ C₃ D X Y, ?_, ?_⟩
  · have he := affine_ghost B B₁ C C₁ C₂ C₃ D X Y posB posC posD
    change _ = ((fpOverlap p 0 1)⁻¹ * (fpOverlap p 0 2)⁻¹ * (fpOverlap p 0 3)⁻¹)^3 * fourPointInvariant p at he
    simpa only [hop, hA'] using he
  · rw [← hτ]
    exact affine_traces B B₁ C C₁ C₂ C₃ D X Y posB.ne' posC.ne' posD.ne' hp

theorem exists_chart_native_traces (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i))
    (hA : 0 < fourPointInvariant q) :
    ∃ d : Chart, octNormSq d.ghost ≠ 0 ∧
      (∀ i j, i ≠ j → d.traces.o i j = (nativeTraceData q).o i j) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → d.traces.R i j k = (nativeTraceData q).R i j k) ∧
      (∀ i, i ≠ 0 → d.traces.om i = (nativeTraceData q).om i) := by
  obtain ⟨d,hd,hrest⟩ := exists_chart_native_traces_with_ghost q hq hA
  refine ⟨d,?_,hrest⟩
  rw [hd]
  have h1 := (overlap_bounds_of_fourPoint_pos q hq hA 0 1 (by decide)).1
  have h2 := (overlap_bounds_of_fourPoint_pos q hq hA 0 2 (by decide)).1
  have h3 := (overlap_bounds_of_fourPoint_pos q hq hA 0 3 (by decide)).1
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (inv_ne_zero h1.ne')
    (inv_ne_zero h2.ne')) (inv_ne_zero h3.ne'))) hA.ne'

end AlbertSequential.OctonionicWalkComparison
