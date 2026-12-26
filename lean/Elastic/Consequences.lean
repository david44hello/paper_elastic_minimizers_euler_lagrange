-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Growth
public import Elastic.Lipschitz
public import Elastic.TestFunction

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius
open TopologicalSpace
variable {W : Density 3} {U : Set (Space 3)} {h : Space 3 → Space 3}
    {p q s : ℝ} {y : Field 3}

/-- The geometric conclusion needed from Proposition 6.3. -/
def pinch (U : Set (Space 3)) (y : Field 3) : Prop :=
  (¬ InjOn y.val (closure U)) ∧
    ∃ K ⊆ U, IsCompact K ∧ ∃ T : Set ℝ, volume T ≠ 0 ∧ ∃ c : ℝ, 0 < c ∧ longCircles y K T c

/-- The portion of Lemma 2.2 used for the last two contradictions. -/
def regularCircles (U : Set (Space 3)) (y : Field 3) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ z, cylindrical y K z ∧
    AEMeasurable (circleJac y z) (volume.restrict K) ∧
    (∀ᵐ x ∂volume.restrict K, circleJac y z x ≤ ENNReal.ofReal ‖cof (y.grad x)‖) ∧
    ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K z t r

theorem meas_height (hy : admissible U h W y) {K : Set (Space 3)} (hK : K ⊆ U) :
    AEMeasurable (height y) (volume.restrict K) := by
  have hc : Continuous (fun x : Space 3 => x 2) := by fun_prop
  exact (hc.comp_aestronglyMeasurable hy.2.2.1.1.aestronglyMeasurable).aemeasurable.mono_measure
    (Measure.restrict_mono hK le_rfl)

theorem meas_jac (hy : admissible U h W y) {K : Set (Space 3)} (hK : K ⊆ U) :
    AEMeasurable (volumeJac y) (volume.restrict K) :=
  (det_measurable hy.2.2.1).ennreal_ofReal.mono_measure (Measure.restrict_mono hK le_rfl)

/-- Consequences for every admissible field for which the pinch and
coarea conclusions have been proved, at or above the critical exponent. -/
theorem stress_of_pinch (hU : volume U < ∞) (hy : admissible U h W y)
    (hq : 2 < q) (hs : 1/(q-2) ≤ s) (hw : W1 W) (hg : W2 W p q s) (hder : W3 W s)
    (hreg : regularCircles U y) (hpinch : pinch U y) :
    (¬ locallyL1 U (fun x => stress W (y.grad x))) ∧
    essInf (fun x => (y.grad x).det) (volume.restrict U) = 0 ∧
    ¬ InjOn y.val (closure U) := by
  obtain ⟨hhome,K,hK,hkc,T,hT,c,hc,hp⟩ := hpinch
  have hd := denseRange_denseSeq (Space 2)
  have hr (i : ℕ) := hreg K hK hkc (denseSeq (Space 2) i)
  have hq1 : 1 < q := by linarith
  have hdv := singular_divergence hT hc hp hq hs hd (fun i => (hr i).1)
    (meas_height hy hK) (meas_jac hy hK) (fun i => (hr i).2.1)
    (fun i => (hr i).2.2.1) (fun i => (hr i).2.2.2)
    ((lintegral_mono_set hK).trans_lt (finite_cofactor_power hg hw hU hy hq1))
  have hq' : 0 < q - 2 := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  exact ⟨stress_not_locally_integrable hw hder hU hy hK hkc hdv,
    jacobian_essInf hK (positive_jacobian hw hy) hs'
      ((lintegral_mono_set hK).trans_lt (finite_cofactor hg hw hU hy hq1)) hdv, hhome⟩

theorem not_lipschitz_of_pinch (ho : IsOpen U) (hU : volume U < ∞) (hy : admissible U h W y)
    (hs : 1 ≤ s) (hw : W1 W) (hg : W2 W p q s)
    (hreg : regularCircles U y) (hpinch : pinch U y) (L : ℝ≥0) :
    ¬ LipschitzOnWith L y.val U := by
  intro hL
  obtain ⟨_,K,hK,hkc,T,hT,c,hc,hp⟩ := hpinch
  obtain ⟨M,hM,hb⟩ := weak_cofactor_bound ho hy.2.2.1 hL
  have hr (i : ℕ) := hreg K hK hkc (denseSeq (Space 2) i)
  exact no_bounded_circle_jac hT hc hp hs (denseRange_denseSeq (Space 2))
    (fun i => (hr i).1) (meas_height hy hK) (meas_jac hy hK)
    (fun i => (hr i).2.1) (fun i => (hr i).2.2.2)
    ((lintegral_mono_set hK).trans_lt (finite_inverse_power hg hw hU hy)) hM
    (fun i => by
      filter_upwards [(hr i).2.2.1, ae_restrict_of_ae_restrict_of_subset hK hb] with x hx hx'
      exact hx.trans hx')

/-- It suffices to obtain the coarea conclusions and the geometric pinch
uniformly for the prescribed sublevel of a single body. -/
def sublevelPinch (U : Set (Space 3)) (h : Space 3 → Space 3) (W : Density 3) : Prop :=
  ∀ y, admissible U h W y → energy U W y ≤ minimum U h W + 1 →
    regularCircles U y ∧ pinch U y

theorem near_min_of_pinch (hb : body U h) (hpinch : sublevelPinch U h W)
    (hq : 2 < q) (hs : 1/(q-2) ≤ s) (hw : W1 W) (hg : W2 W p q s) (hder : W3 W s) :
    nearMin U h W := by
  intro y hy hle
  obtain ⟨hr, hp⟩ := hpinch y hy hle
  obtain ⟨hbad, hess, hhome⟩ :=
    stress_of_pinch hb.2.1.measure_lt_top hy hq hs hw hg hder hr hp
  exact ⟨hbad, bad_test hb.1 hbad, hess, hhome⟩

theorem gap_of_pinch (hb : body U h) (hpinch : sublevelPinch U h W)
    (hs : 1 ≤ s) (hw : W1 W) (hg : W2 W p q s)
    (hadm : ∃ y, admissible U h W y ∧ ∃ L, LipschitzOnWith L y.val U) :
    gap U h W := by
  obtain ⟨w,hw',hl⟩ := hadm
  have hmin : minimum U h W < ∞ :=
    (iInf₂_le w hw').trans_lt hw'.2.2.2
  refine ⟨?_, (iInf₂_le w (show admissible U h W w ∧ ∃ L, LipschitzOnWith L w.val U
    from ⟨hw', hl⟩)).trans_lt hw'.2.2.2⟩
  refine lt_of_lt_of_le (show minimum U h W < minimum U h W + 1 by
    exact ENNReal.lt_add_right hmin.ne one_ne_zero) ?_
  refine le_iInf₂ fun y hy => ?_
  obtain ⟨hy,L,hL⟩ := hy
  by_contra! hle
  obtain ⟨hr, hp⟩ := hpinch y hy hle.le
  exact not_lipschitz_of_pinch hb.1 hb.2.1.measure_lt_top hy hs hw hg hr hp L hL


end Elastic
