-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Plane

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def comparison : Field 2 := ⟨datum, fun x => !![1, 0; 2*x 0*x 1, x 0 ^ 2]⟩

theorem comparison_det (x : Space 2) : (comparison.grad x).det = x 0 ^ 2 := by
  simp [comparison, Matrix.det_fin_two]

theorem coordinates :
    MeasurePreserving (fun x : Space 2 => (x 0, x 1)) volume
      ((volume : Measure ℝ).prod volume) :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

/-- The comparison determinant integrated on a vertical strip. The
height of the square is two, regardless of the width of the strip. -/
theorem strip_integral (S : Set ℝ) (hS : MeasurableSet S) :
    (∫⁻ x in {x : Space 2 | x 0 ∈ S ∧ x 1 ∈ Ioo (-1 : ℝ) 1}, volumeJac comparison x) =
    ∫⁻ t in S, 2 * ENNReal.ofReal (t ^ 2) := by
  let f : ℝ × ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (u.1 ^ 2)
  have hf : Measurable f := by unfold f; fun_prop
  simp only [volumeJac, comparison_det]
  refine (coordinates.setLIntegral_comp_preimage (hS.prod measurableSet_Ioo) hf).trans ?_
  rw [setLIntegral_prod f hf.aemeasurable]
  refine lintegral_congr (fun t => ?_)
  simp [f, Real.volume_Ioo]
  norm_num
  exact mul_comm _ _

theorem area_strip (degree : Published.degreePlane) {p : ℝ} (hp : 2 < p)
    {y : Field 2} (hy : positiveSquare p y) (he : EqOn y.val datum (frontier square))
    (hz : positiveSquare p comparison)
    {K : Set (Space 2)} (hK : K ⊆ square)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ x in K ∩ {x | y.val x 0 ∈ S}, volumeJac y x) ≤
      ∫⁻ t in S, 2 * ENNReal.ofReal (t ^ 2) := by
  let V : Set (Space 2) := {z | z 0 ∈ S}
  have hV : MeasurableSet V := (by fun_prop : Measurable (fun z : Space 2 => z 0)) hS
  have hh := degree p hp y comparison hy hz he V hV
  rw [← strip_integral S hS]
  refine le_trans (lintegral_mono_set (show K ∩ {x | y.val x 0 ∈ S} ⊆ square ∩ y.val ⁻¹' V from inter_subset_inter hK Subset.rfl)) ?_
  rw [hh]
  refine lintegral_mono_set ?_
  exact fun x hx => ⟨hx.2, abs_lt.mp hx.1.2⟩

theorem row_measurable {p : ℝ} {y : Field 2} (hy : positiveSquare p y) :
    AEMeasurable (rowLength y) (volume.restrict square) := by
  have h : Continuous (fun A : Mat 2 => ‖(!₂[A 0 0, A 0 1] : Space 2)‖) := by
    fun_prop
  exact (h.comp_aestronglyMeasurable hy.2.1.2.1.aestronglyMeasurable).aemeasurable.ennreal_ofReal

theorem measurable_strip {p : ℝ} {y : Field 2} (hy : positiveSquare p y)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K)
    {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (K ∩ {x | y.val x 0 ∈ S}) := by
  have h : ContinuousOn (fun x => y.val x 0) K :=
    (show Continuous (fun x : Space 2 => x 0) by fun_prop).comp_continuousOn
      (hy.1.mono (hK.trans subset_closure))
  classical
  have hm := h.measurable_piecewise (continuous_const (y := (0 : ℝ))).continuousOn hkc.measurableSet
  convert hkc.measurableSet.inter (hm hS) using 1
  ext x
  by_cases hx : x ∈ K <;> simp [hx]

theorem level_mem {p : ℝ} {y : Field 2} (hy : positiveSquare p y)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K) (t : ℝ) :
    ∀ᵐ x ∂level y K t, x ∈ K ∧ y.val x 0 = t :=
  ae_restrict_mem (measurable_strip hy hK hkc (measurableSet_singleton t))

/-- Localize weighted scalar coarea by a measurable set of levels. -/
theorem coarea_strip (coarea : Published.coareaPlane) {p : ℝ} (hp : 2 < p)
    {y : Field 2} (hy : positiveSquare p y)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K)
    {S : Set ℝ} (hS : MeasurableSet S)
    {f : Space 2 → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict K)) :
    (∫⁻ t in S, ∫⁻ x, f x ∂level y K t) =
      ∫⁻ x in K ∩ {x | y.val x 0 ∈ S}, f x * rowLength y x := by
  classical
  let E := K ∩ {x | y.val x 0 ∈ S}
  have hE : MeasurableSet E := measurable_strip hy hK hkc hS
  have hh := (coarea p hp y hy K hkc hK (E.indicator f) (hf.indicator hE)).2.2
  rw [← lintegral_indicator hS]
  refine Eq.trans ?_ (hh.trans ?_)
  · refine lintegral_congr (fun t => ?_)
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      refine lintegral_congr_ae ?_
      filter_upwards [level_mem hy hK hkc t] with x hx
      exact (indicator_of_mem (show x ∈ E from ⟨hx.1, show y.val x 0 ∈ S by rw [hx.2]; exact ht⟩) f).symm
    · rw [indicator_of_notMem ht]
      rw [← lintegral_zero (μ := level y K t)]
      refine lintegral_congr_ae ?_
      filter_upwards [level_mem hy hK hkc t] with x hx
      exact (indicator_of_notMem (show x ∉ E from fun h => ht (hx.2 ▸ h.2)) f).symm
  · simp_rw [← indicator_mul_left]
    rw [lintegral_indicator hE, Measure.restrict_restrict hE,
      inter_eq_self_of_subset_left (show E ⊆ K from inter_subset_left)]

theorem area_on_levels (degree : Published.degreePlane) (coarea : Published.coareaPlane)
    {p : ℝ} (hp : 2 < p) {y : Field 2} (hy : positiveSquare p y)
    (he : EqOn y.val datum (frontier square)) (hz : positiveSquare p comparison)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K) :
    ∀ᵐ t : ℝ, (∫⁻ x, volumeJac y x / rowLength y x ∂level y K t) ≤
      2 * ENNReal.ofReal (t ^ 2) := by
  have hf : AEMeasurable (fun x => volumeJac y x / rowLength y x) (volume.restrict K) :=
    ((jac_measurable hy).div (row_measurable hy)).mono_measure (Measure.restrict_mono hK le_rfl)
  have hm := (coarea p hp y hy K hkc hK _ hf).2.1
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hm
  intro S hS _
  rw [coarea_strip coarea hp hy hK hkc hS hf]
  refine le_trans (lintegral_mono fun x => ?_) (area_strip degree hp hy he hz hK hS)
  rw [div_eq_mul_inv, mul_assoc, mul_comm (rowLength y x)⁻¹]
  exact mul_le_of_le_one_right (by positivity) (ENNReal.mul_inv_le_one _)

theorem good_rows {p : ℝ} {y : Field 2} (hy : positiveSquare p y) :
    ∀ᵐ x ∂volume.restrict square,
      volumeJac y x ≠ 0 ∧ volumeJac y x ≠ ∞ ∧ rowLength y x ≠ 0 ∧ rowLength y x ≠ ∞ := by
  filter_upwards [hy.2.2.2] with x hx
  refine ⟨(ENNReal.ofReal_pos.mpr hx).ne', ENNReal.ofReal_ne_top, ?_, ENNReal.ofReal_ne_top⟩
  refine (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ?_)).ne'
  intro h
  apply hx.ne'
  apply Matrix.det_eq_zero_of_row_eq_zero 0
  intro j
  have hh := congrArg (fun v : Space 2 => v j) h
  fin_cases j <;> simpa using hh

/-- Ambient null sets meet almost every level in a null set. -/
theorem transfer_to_levels (coarea : Published.coareaPlane) {p : ℝ} (hp : 2 < p)
    {y : Field 2} (hy : positiveSquare p y)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K)
    {P : Space 2 → Prop} (h : ∀ᵐ x ∂volume.restrict square, P x) :
    ∀ᵐ t, ∀ᵐ x ∂level y K t, P x := by
  classical
  obtain ⟨N,hN,hmeas,hnull⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_restrict_of_ae_restrict_of_subset hK h))
  let f := N.indicator (fun _ => (1 : ℝ≥0∞))
  have hc := coarea p hp y hy K hkc hK f (measurable_const.indicator hmeas).aemeasurable
  have hz : (∫⁻ x in K, f x * rowLength y x) = 0 := by
    refine Eq.trans (lintegral_congr_ae ?_) (lintegral_zero (μ := volume.restrict K))
    filter_upwards [ae_iff.mpr (show volume.restrict K {x | ¬ x ∉ N} = 0 by simpa using hnull)]
      with x hx
    simp [f, hx]
  filter_upwards [(lintegral_eq_zero_iff' hc.2.1).mp (hc.2.2.trans hz)] with t ht
  have hz' : level y K t N = 0 := by
    simpa only [f, lintegral_indicator_const hmeas, one_mul, Pi.zero_apply] using ht
  exact ae_iff.mpr (measure_mono_null hN hz')

theorem row_le (y : Field 2) (x : Space 2) :
    rowLength y x ≤ ENNReal.ofReal ‖y.grad x‖ := by
  apply ENNReal.ofReal_le_ofReal
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp [Fin.sum_univ_two]
  positivity

theorem row_budget {p : ℝ} (hp : 2 < p) {y : Field 2} (hy : positiveSquare p y)
    {K : Set (Space 2)} (hK : K ⊆ square) :
    (∫⁻ x in K, rowLength y x ^ (p-1) * rowLength y x) < ∞ := by
  have hp' : 0 ≤ p - 1 := by linarith
  refine lt_of_le_of_lt ?_ hy.2.2.1
  refine le_trans ?_ (lintegral_mono_set hK)
  refine lintegral_mono (fun x => ?_)
  change (rowLength y x) ^ (p-1) * rowLength y x ≤ ENNReal.ofReal ‖y.grad x‖ ^ p
  have he := ENNReal.rpow_add_of_nonneg (x := rowLength y x) (p-1) 1 hp' zero_le_one
  rw [sub_add_cancel, ENNReal.rpow_one] at he
  rw [← he]
  exact ENNReal.rpow_le_rpow (row_le y x) (by linarith)

end Elastic
