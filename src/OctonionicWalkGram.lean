/- SPDX-License-Identifier: Apache-2.0 -/
module

public import OctonionicChartBinding
public import LengthSeven.ComparisonForm.CliffordWalkSpace
public import NegativeGramTransport

/-! The octonionic and Clifford comparison forms agree on all histories of
length at most four by the universal polynomial in the thirteen measured traces. -/
@[expose] public section
noncomputable section

namespace AlbertSequential.OctonionicWalkComparison.Chart

open LengthSeven LengthSeven.TableModel LemmaB

/-- Agreement on the six transition probabilities, four shape invariants
and three real parts indexed by the middle letter. -/
structure RealizesTraces (d : Chart) (τ : TraceData) : Prop where
  overlap : ∀ i j, i ≠ j → d.traces.o i j = τ.o i j
  triangle : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → d.traces.R i j k = τ.R i j k
  omega : ∀ i, i ≠ 0 → d.traces.om i = τ.om i

theorem octComparison_hypotheses_of_traces (d : Chart) (hghost : octNormSq d.ghost ≠ 0)
    (τ : TraceData) (h : d.RealizesTraces τ) : AlgebraicWalkHypotheses d.walkSpace τ := by
  have w := d.octComparison_hypotheses hghost
  constructor
  · intro x hx
    exact (w.singleton x hx).trans (h.overlap 0 x hx.symm)
  · intro x y z ho
    obtain ⟨hx, hy, hz, hxy, hyz, hxz⟩ := ho
    rw [w.six x y z ⟨hx,hy,hz,hxy,hyz,hxz⟩, h.overlap 0 x hx.symm,
      h.overlap x y hxy, h.triangle 0 y z hy.symm hyz hz.symm]
  · intro t q v hq ht
    rw [← h.overlap q v hq]
    exact w.r1 t q v hq ht
  · intro t q v z hq hv hz ht
    rw [← h.triangle q v z hq hv hz]
    exact w.r2 t q v z hq hv hz ht
  · intro x y z ho
    rw [← h.omega y ho.2.1]
    exact w.r3 x y z ho

theorem octComparisonGram_eq_upsilon (d : Chart) (hghost : octNormSq d.ghost ≠ 0)
    (τ : TraceData) (h : d.RealizesTraces τ) (u v : List Letter)
    (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    d.form (d.path u) (d.path v) =
      MvPolynomial.eval₂ (Int.castRingHom ℝ) (walkTraceCoordinates τ) (walkUpsilon (u ++ v.reverse)) := by
  rw [d.path_eq_walkSpace u, d.path_eq_walkSpace v, ← d.walkSpace_form]
  exact algebraicWalk_gram_eq_upsilon _ τ (d.octComparison_hypotheses_of_traces hghost τ h) u v hu hv

theorem octComparisonGram_eq_clifford (d : Chart) (hghost : octNormSq d.ghost ≠ 0)
    (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q)
    (h : d.RealizesTraces (nativeTraceData q)) (u v : List Letter)
    (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    d.form (d.path u) (d.path v) =
      cliffordComparisonForm (nativeCliffordParams q) (cliffordComparisonPath (nativeCliffordParams q) u)
        (cliffordComparisonPath (nativeCliffordParams q) v) :=
  (d.octComparisonGram_eq_upsilon hghost _ h u v hu hv).trans
    (native_cliffordComparisonGram_eq_upsilon q hq hA u v hu hv).symm

theorem octComparisonGram_eq_Q (d : Chart) (hghost : octNormSq d.ghost ≠ 0)
    (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q)
    (h : d.RealizesTraces (nativeTraceData q)) (u v : List Letter)
    (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    d.walkSpace.form (d.walkSpace.pathVec u) (d.walkSpace.pathVec v) =
      Q (nativeCliffordParams q) (uhat (nativeCliffordParams q) u) (uhat (nativeCliffordParams q) v) := by
  rw [walkSpace_form, ← path_eq_walkSpace, ← path_eq_walkSpace,
    d.octComparisonGram_eq_clifford hghost q hq hA h u v hu hv, cliffordComparisonPath_gram]

theorem gram_eq_octComparison_of_gram28Hyp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (W : WalkForm V) (d : Chart) (hghost : octNormSq d.ghost ≠ 0) (q : Fin 4 → Albert)
    (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q)
    (hd : d.RealizesTraces (nativeTraceData q)) (S : Set (Word Letter))
    (h : Gram28Hyp W (nativeTraceData q) S) (hrep : W.Reproduces S (nativeWordProbability q (q 0)))
    (u v : List Letter) (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    W.form (W.pathVec u) (W.pathVec v) = d.form (d.path u) (d.path v) :=
  (native_gram_eq_cliffordComparison_of_gram28Hyp W q hq hA S h hrep u v hu hv).trans
    (d.octComparisonGram_eq_clifford hghost q hq hA hd u v hu hv).symm

def mu (d : Chart) (i : Fin 3) : ℝ := d.mass i.succ - 1

private theorem native_roomMu (d : Chart) (q : Fin 4 → Albert)
    (hd : d.RealizesTraces (nativeTraceData q)) (i : Fin 3) :
    roomMu (nativeCliffordParams q) i = d.mu i := by
  have he (k : Fin 4) (hk : 0 ≠ k) : fpOverlap q 0 k = (d.mass k)⁻¹ := by
    have hw : d.edgeWeight 0 k = 1 := by fin_cases k <;> rfl
    simpa [traces, nativeTraceData, overlap, hw] using (hd.overlap 0 k hk).symm
  fin_cases i
  · change (fpOverlap q 0 1)⁻¹ - 1 = d.mass 1 - 1
    rw [he 1 (by decide), inv_inv]
  · change (fpOverlap q 0 2)⁻¹ - 1 = d.mass 2 - 1
    rw [he 2 (by decide), inv_inv]
  · change (fpOverlap q 0 3)⁻¹ - 1 = d.mass 3 - 1
    rw [he 3 (by decide), inv_inv]

private theorem native_mu (d : Chart) (q : Fin 4 → Albert) (hd : d.RealizesTraces (nativeTraceData q)) :
    (nativeCliffordParams q).μ = d.mu 0 * d.mu 1 * d.mu 2 := by
  rw [← native_roomMu d q hd 0, ← native_roomMu d q hd 1, ← native_roomMu d q hd 2]
  rfl

/-- The three normalized vectors in the span of the actual octonionic histories.
Here the factor in their Gram matrix is the squared norm of the chart associator divided by four. -/
def HasNegativeGram (d : Chart) (q : Fin 4 → Albert) : Prop :=
  let Δ := octNormSq d.ghost
  ∃ X : Fin 3 → Frames,
    (∀ i, X i ∈ Submodule.span ℝ (Set.range (fun k : Fin 28 => d.path (LengthSeven.word28 k)))) ∧
    (∀ i, d.form (X i) (X i) = Δ * (1 + (d.mu i)^2 / (d.mu 0 * d.mu 1 * d.mu 2))) ∧
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      d.form (X i) (X j) = -Δ * (1 + 1 / d.mu k)) ∧
    (Matrix.of fun i j => d.form (X i) (X j)).det =
      -4 * Δ^3 / ((1-fpOverlap q 0 1)*(1-fpOverlap q 0 2)*(1-fpOverlap q 0 3)) ∧
    (Matrix.of fun i j => d.form (X i) (X j)).det < 0

theorem exists_normalised_negative_gram (d : Chart) (hghost : octNormSq d.ghost ≠ 0)
    (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q)
    (hd : d.RealizesTraces (nativeTraceData q))
    (hΔ : octNormSq d.ghost = (nativeCliffordParams q).Dhat) : d.HasNegativeGram q := by
  have lengths : ∀ i : Fin 28, (LengthSeven.word28 i).length ≤ 4 := by decide
  have cert := negativeGram_of_pathGram d.walkSpace q hq hA (fun i j =>
    d.octComparisonGram_eq_Q hghost q hq hA hd _ _ (lengths i) (lengths j))
  unfold HasNegativeGram
  rw [hΔ, ← native_mu d q hd]
  simpa only [← path_eq_walkSpace, walkSpace_form, ← native_roomMu d q hd,
    nativeCliffordParams] using cert


end AlbertSequential.OctonionicWalkComparison.Chart

namespace AlbertSequential.OctonionicWalkComparison

open LengthSeven

/-- A chart obtained from the generating quadruple by octonionic normal form. -/
def nativeChart (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q) : Chart :=
  (exists_chart_native_traces_with_ghost q hq hA).choose

private theorem nativeChart_spec (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i))
    (hA : 0 < fourPointInvariant q) :
    let d := nativeChart q hq hA
    octNormSq d.ghost = (TableModel.nativeCliffordParams q).Dhat ∧
      d.RealizesTraces (nativeTraceData q) := by
  obtain ⟨hg, ho, hr, hw⟩ := (exists_chart_native_traces_with_ghost q hq hA).choose_spec
  refine ⟨hg.trans ?_, ho, hr, hw⟩
  have hb := (overlap_bounds_of_fourPoint_pos q hq hA 0 1 (by decide)).1.ne'
  have hc := (overlap_bounds_of_fourPoint_pos q hq hA 0 2 (by decide)).1.ne'
  have hd := (overlap_bounds_of_fourPoint_pos q hq hA 0 3 (by decide)).1.ne'
  unfold TableModel.nativeCliffordParams
  rw [LemmaB.Traces.Dhat_toParams _ hb hc hd, Uniform.native_Acal]
  rfl

/-- Lemma 5.6. All short walk relations hold in the octonionic chart, and their
Gram entries are evaluations of the universal walk polynomial. -/
theorem native_tablemodel (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q) :
    let d := nativeChart q hq hA
    AlgebraicWalkHypotheses d.walkSpace (nativeTraceData q) ∧
      ∀ u v : List Letter, u.length ≤ 4 → v.length ≤ 4 →
        d.form (d.path u) (d.path v) =
          MvPolynomial.eval₂ (Int.castRingHom ℝ) (walkTraceCoordinates (nativeTraceData q))
            (walkUpsilon (u ++ v.reverse)) := by
  obtain ⟨hΔ, ht⟩ := nativeChart_spec q hq hA
  have hg := hΔ.trans_ne (TableModel.comparison_Dhat_native q hq hA).ne'
  exact ⟨Chart.octComparison_hypotheses_of_traces _ hg _ ht,
    Chart.octComparisonGram_eq_upsilon _ hg _ ht⟩

/-- Lemma 5.7. The short probabilities and the corner hypotheses fix the
Gram entries to those of the actual twisted octonionic comparison form. -/
theorem native_gram28 {V : Type*} [AddCommGroup V] [Module ℝ V] (W : WalkForm V)
    (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q)
    (S : Set (Word Letter)) (h : Gram28Hyp W (nativeTraceData q) S)
    (hr : W.Reproduces S (nativeWordProbability q (q 0))) (u v : List Letter)
    (hu : u.length ≤ 4) (hv : v.length ≤ 4) :
    let d := nativeChart q hq hA
    W.form (W.pathVec u) (W.pathVec v) = d.form (d.path u) (d.path v) := by
  obtain ⟨hΔ, ht⟩ := nativeChart_spec q hq hA
  have hg := hΔ.trans_ne (TableModel.comparison_Dhat_native q hq hA).ne'
  exact Chart.gram_eq_octComparison_of_gram28Hyp W _ hg q hq hA ht S h hr u v hu hv

/-- Lemma 5.8. Three vectors in the span of the 28 octonionic histories have
the printed normalized Gram entries and strictly negative determinant. -/
theorem native_negative (q : Fin 4 → Albert) (hq : ∀ i, IsAtom (q i)) (hA : 0 < fourPointInvariant q) :
    (nativeChart q hq hA).HasNegativeGram q := by
  obtain ⟨hΔ, ht⟩ := nativeChart_spec q hq hA
  have hg := hΔ.trans_ne (TableModel.comparison_Dhat_native q hq hA).ne'
  exact Chart.exists_normalised_negative_gram _ hg q hq hA ht hΔ


end AlbertSequential.OctonionicWalkComparison
