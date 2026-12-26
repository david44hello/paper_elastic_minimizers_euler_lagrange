-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Slices

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def height (y : Field 3) (x : Space 3) : ℝ := y.val x 2
/-- Weighted cylindrical coarea localized to the heights in a Borel set.
This is an intermediate assertion for the map (height, radial distance). -/
def cylindrical (y : Field 3) (K : Set (Space 3)) (z : Space 2) : Prop :=
  ∀ f : Space 3 → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
    AEMeasurable (fun v : ℝ × ℝ => ∫⁻ x, f x ∂circleMeasure y K z v.1 v.2) radialPlane ∧
    ∀ S : Set ℝ, MeasurableSet S →
      (∫⁻ t in S, ∫⁻ r in Ioi 0, ∫⁻ x, f x ∂circleMeasure y K z t r) =
      ∫⁻ x in height y ⁻¹' S, f x * circleJac y z x ∂volume.restrict K

theorem radial_measurable {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f radialPlane) :
    ∀ᵐ t, AEMeasurable (fun r => f (t,r)) (volume.restrict (Ioi 0)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Ioi (0:ℝ))) hf.ae_eq_mk] with t ht
  exact ⟨fun r => hf.mk f (t,r), hf.measurable_mk.comp measurable_prodMk_left, ht⟩

/-- Domination by a single integrable spatial weight gives simultaneous
bounds independent of the centre. -/
theorem budget_of_coarea {y : Field 3} {K : Set (Space 3)} {z : ℕ → Space 2}
    (hco : ∀ i, cylindrical y K (z i)) (hh : AEMeasurable (height y) (volume.restrict K))
    {f : Space 2 → Space 3 → ℝ≥0∞}
    (hf : ∀ i, AEMeasurable (f (z i)) (volume.restrict K))
    {w : Space 3 → ℝ≥0∞} (hw : (∫⁻ x in K, w x) < ∞)
    (hbound : ∀ i, ∀ᵐ x ∂volume.restrict K, f (z i) x * circleJac y (z i) x ≤ w x) :
    controlled (slices y K z f) := by
  let μ := (volume.restrict K).withDensity w
  have hμ : IsFiniteMeasure μ := by
    constructor
    rw [show μ = _ from rfl, withDensity_apply w MeasurableSet.univ, setLIntegral_univ]
    exact hw
  have hν : AEMeasurable (height y) μ := hh.mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨μ.map (height y), by infer_instance, ?_, ?_, ?_⟩
  · intro i
    exact AEMeasurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun v : ℝ × ℝ => slices y K z f i v.1 v.2) (hco i _ (hf i)).1
  · intro i S hS
    unfold slices
    rw [(hco i _ (hf i)).2 S hS, Measure.map_apply_of_aemeasurable hν hS]
    unfold μ
    rw [withDensity_apply' w]
    exact lintegral_mono_ae (ae_restrict_of_ae (hbound i))
  · intro i
    exact radial_measurable (hco i _ (hf i)).1

theorem power_budget {y : Field 3} {K : Set (Space 3)} {z : ℕ → Space 2}
    (hco : ∀ i, cylindrical y K (z i)) (hh : AEMeasurable (height y) (volume.restrict K))
    {q : ℝ} (hq : 1 < q)
    (hJ : ∀ i, AEMeasurable (circleJac y (z i)) (volume.restrict K))
    (hbound : ∀ i, ∀ᵐ x ∂volume.restrict K, circleJac y (z i) x ≤ ENNReal.ofReal ‖cof (y.grad x)‖)
    (hfin : (∫⁻ x in K, ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) < ∞) :
    controlled (slices y K z (fun u x => circleJac y u x ^ (q-1))) := by
  refine budget_of_coarea hco hh (fun i => (hJ i).pow_const _) hfin ?_
  intro i
  filter_upwards [hbound i] with x hx
  have he := ENNReal.rpow_add_of_nonneg (x := circleJac y (z i) x) (q-1) 1
    (by linarith) zero_le_one
  rw [sub_add_cancel, ENNReal.rpow_one] at he
  rw [← he]
  exact ENNReal.rpow_le_rpow hx (by linarith)

theorem circle_null_transfer {y : Field 3} {K : Set (Space 3)} {z : Space 2}
    (hco : cylindrical y K z) {P : Space 3 → Prop} (h : ∀ᵐ x ∂volume.restrict K, P x) :
    ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ᵐ x ∂circleMeasure y K z t r, P x := by
  classical
  obtain ⟨N,hN,hmeas,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let f := N.indicator (fun _ => (1 : ℝ≥0∞))
  let G := fun v : ℝ × ℝ => ∫⁻ x, f x ∂circleMeasure y K z v.1 v.2
  obtain ⟨hG,he⟩ := hco f (measurable_const.indicator hmeas).aemeasurable
  have hh := he univ MeasurableSet.univ
  have hz : (∫⁻ x in K, f x * circleJac y z x) = 0 := by
    refine Eq.trans (lintegral_congr_ae ?_) (lintegral_zero (μ := volume.restrict K))
    filter_upwards [ae_iff.mpr (show volume.restrict K {x | ¬ x ∉ N} = 0 by simpa using hnull)]
      with x hx
    simp [f, hx]
  rw [preimage_univ, setLIntegral_univ, setLIntegral_univ, hz] at hh
  have hzero : (∫⁻ v, G v ∂radialPlane) = 0 :=
    (lintegral_prod (μ := volume) (ν := volume.restrict (Ioi (0:ℝ))) G hG).trans hh
  have hae := (lintegral_eq_zero_iff' hG).mp hzero
  filter_upwards [Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Ioi (0:ℝ))) hae] with t ht
  filter_upwards [ht] with r hr
  have hz' : circleMeasure y K z t r N = 0 := by
    simpa only [G, f, lintegral_indicator_const hmeas, one_mul, Pi.zero_apply] using hr
  exact ae_iff.mpr (measure_mono_null hN hz')

def singularWeight {n : ℕ} (s : ℝ) (y : Field n) (x : Space n) : ℝ≥0∞ :=
  volumeJac y x ^ (-(s+1)) * ENNReal.ofReal ‖cof (y.grad x)‖

theorem singular_divergence {y : Field 3} {K : Set (Space 3)} {T : Set ℝ}
    (hT : volume T ≠ 0) {c : ℝ} (hc : 0 < c) (hpinch : longCircles y K T c)
    {q s : ℝ} (hq : 2 < q) (hs : 1 / (q - 2) ≤ s)
    {z : ℕ → Space 2} (hd : DenseRange z)
    (hco : ∀ i, cylindrical y K (z i)) (hh : AEMeasurable (height y) (volume.restrict K))
    (hdm : AEMeasurable (volumeJac y) (volume.restrict K))
    (hJ : ∀ i, AEMeasurable (circleJac y (z i)) (volume.restrict K))
    (hbound : ∀ i, ∀ᵐ x ∂volume.restrict K, circleJac y (z i) x ≤ ENNReal.ofReal ‖cof (y.grad x)‖)
    (hreg : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K (z i) t r)
    (hfin : (∫⁻ x in K, ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) < ∞) :
    (∫⁻ x in K, singularWeight s y x) = ∞ := by
  by_contra h
  refine stress_section hT hc hpinch hq hs hd hreg
    (power_budget hco hh (by linarith : 1 < q) hJ hbound hfin) ?_
  refine budget_of_coarea hco hh (fun _ => hdm.pow_const _) (lt_top_iff_ne_top.mpr h) ?_
  intro i
  filter_upwards [hbound i] with x hx
  exact mul_le_mul_right hx _

theorem no_bounded_circle_jac {y : Field 3} {K : Set (Space 3)} {T : Set ℝ}
    (hT : volume T ≠ 0) {c : ℝ} (hc : 0 < c) (hpinch : longCircles y K T c)
    {s : ℝ} (hs : 1 ≤ s)
    {z : ℕ → Space 2} (hd : DenseRange z)
    (hco : ∀ i, cylindrical y K (z i)) (hh : AEMeasurable (height y) (volume.restrict K))
    (hdm : AEMeasurable (volumeJac y) (volume.restrict K))
    (hJ : ∀ i, AEMeasurable (circleJac y (z i)) (volume.restrict K))
    (hreg : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K (z i) t r)
    (hfin : (∫⁻ x in K, volumeJac y x ^ (-s)) < ∞)
    {M : ℝ≥0∞} (hm : M ≠ ∞)
    (hbound : ∀ i, ∀ᵐ x ∂volume.restrict K, circleJac y (z i) x ≤ M) : False := by
  refine lipschitz_section hT hc hpinch hs hd hreg
    (fun i => circle_null_transfer (hco i) (hbound i)) ?_
  have hC : M ^ (1+s) < ∞ := ENNReal.rpow_lt_top_of_nonneg (by linarith) hm
  have hweight : (∫⁻ x in K, M ^ (1+s) * volumeJac y x ^ (-s)) < ∞ := by
    rw [lintegral_const_mul' _ _ hC.ne]
    exact ENNReal.mul_lt_top hC hfin
  refine budget_of_coarea hco hh
    (fun i => aemeasurable_const.mul ((hdm.pow_const _).div (hJ i))) hweight ?_
  intro i
  filter_upwards with x
  rw [mul_assoc, div_eq_mul_inv, mul_assoc, mul_comm (circleJac y (z i) x)⁻¹]
  exact mul_le_mul_right (mul_le_of_le_one_right (by positivity) (ENNReal.mul_inv_le_one _)) _

theorem jacobian_essInf {y : Field 3} {U K : Set (Space 3)} (hK : K ⊆ U)
    (hpos : ∀ᵐ x ∂volume.restrict U, 0 < (y.grad x).det)
    {s : ℝ} (hs : 0 < s) (hcof : (∫⁻ x in K, ENNReal.ofReal ‖cof (y.grad x)‖) < ∞)
    (hdiv : (∫⁻ x in K, singularWeight s y x) = ∞) :
    essInf (fun x => (y.grad x).det) (volume.restrict U) = 0 := by
  rw [essInf_eq_sSup]
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · change volume.restrict U {x | (y.grad x).det < 0} = 0
    simpa only [not_le] using ae_iff.mp (hpos.mono (fun _ hx => hx.le))
  · intro a ha
    by_contra! ha'
    have hb : ∀ᵐ x ∂volume.restrict U, a ≤ (y.grad x).det := by
      rw [ae_iff]
      simpa only [not_le] using (show volume.restrict U {x | (y.grad x).det < a} = 0 from ha)
    have hC : ENNReal.ofReal a ^ (-(s+1)) < ∞ :=
      lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr ha').ne'
        ENNReal.ofReal_ne_top)
    have hlt : (∫⁻ x in K, singularWeight s y x) < ∞ := by
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top hC hcof)
      rw [← lintegral_const_mul' _ _ hC.ne]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hK hb] with x hx
      unfold singularWeight volumeJac
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr
        (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (by positivity))) _
    exact hlt.ne hdiv

end Elastic
