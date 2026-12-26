-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.CircleEstimates

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def box : Set (ℝ × ℝ) := Ioo (-(1/16)) (1/16) ×ˢ Ioo (4/5) (17/20)

theorem box_measurable : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Ioo

theorem box_positive : volume box ≠ 0 := by
  refine (isOpen_Ioo.prod isOpen_Ioo).measure_ne_zero _ ⟨(0,33/40), ?_⟩
  norm_num [mem_prod]

theorem box_finite : volume box ≠ ∞ := by
  change ((volume : Measure ℝ).prod volume) (_ ×ˢ _) ≠ ∞
  rw [Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne

theorem box_subset : box ⊆ univ ×ˢ Ioi 0 := fun _ h =>
  ⟨mem_univ _,lt_trans (by norm_num : (0:ℝ) < 4/5) h.2.1⟩

/-- The threshold depends on the fixed energy and volume bounds,
the growth data and the requested length. It is independent of both
the gap-dependent domain and the individual admissible deformation. -/
theorem select_gap_arcs {p q s c : ℝ} {W : Density 3}
    (hc : 0 < c) (hq : 1 < q) (hs : 0 < s) (hw : W1 W) (hg : W2 W p q s)
    {V E : ℝ≥0∞} (hV : V < ∞) (hE : E < ∞) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∀ U h (y Y : Field 3) K, volume U ≤ V → admissible U h W y → energy U W y ≤ E →
      volumeFormula Y → extendsField Y y U → K ⊆ U → MeasurableSet K →
      cylinderCoarea y K 0 → MapsTo y.val K (gapRegion e) →
      ∃ P : Set (ℝ × ℝ), MeasurableSet P ∧ P ⊆ box ∧ volume box / 2 ≤ volume P ∧
        (∀ u ∈ P, circleMeasure y K 0 u.1 u.2 univ < ENNReal.ofReal c) ∧
        ∃ T : Set ℝ, MeasurableSet T ∧ 0 < volume T ∧
          ∀ t ∈ T, ∃ r : ℝ, (t,r) ∈ P := by
  obtain ⟨C,hC,hbound⟩ := uniform_growth hg hw hV hE
  obtain ⟨ε₀,hε,hselect⟩ := short_arcs_selection box_measurable box_positive box_finite hC.ne hc hq hs
  refine ⟨ε₀,hε,?_⟩
  intro e he he' U h y Y K hU hy hey hvol hExt hK hm hco hmaps
  have hsub : volume.restrict box ≤ radialPlane := by
    rw [radialPlane_eq]
    exact Measure.restrict_mono box_subset le_rfl
  have hd := meas_jac hy hK
  have hj := (measurable_circleJac hy.2.2.1 0).mono_measure (Measure.restrict_mono hK le_rfl)
  have hmass : ∀ f, AEMeasurable f (volume.restrict K) →
      AEMeasurable (mass y K f) (volume.restrict box) :=
    fun f hf => (hco f hf).1.mono_measure hsub
  have hG : AEMeasurable (fun v : ℝ × ℝ => circleMeasure y K 0 v.1 v.2 univ)
      (volume.restrict box) := by
    refine (hmass (fun _ => 1) aemeasurable_const).congr ?_
    filter_upwards with v
    simp [mass]
  have hA := hmass _ (hj.pow_const (q-1))
  have hB := hmass (fun x => volumeJac y x ^ (-s) * circleJac y 0 x ^ (-1:ℝ))
    ((hd.pow_const _).mul (hj.pow_const _))
  have hbd := hbound U h y hU hy hey
  have hα : (∫⁻ x in U, ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) ≤ C := by
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ q)]
    exact hbd (fun A => ‖cof A‖ ^ q) (fun _ hdet =>
      le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  have hβ : (∫⁻ x in U, volumeJac y x ^ (-s)) ≤ C := by
    refine le_trans (lintegral_mono_ae ?_) (hbd (fun A => A.det ^ (-s))
      (fun _ _ => le_add_of_nonneg_left (by positivity)))
    filter_upwards [positive_jacobian hw hy] with x hx
    exact (ENNReal.ofReal_rpow_of_pos hx).le
  have hmeas := gap_mass_bounds hw hy hvol hExt hK hm hco box_subset hq (s := s)
  have hest := gap_slice_estimate hw hy hvol hExt hK hm hco box_subset box_measurable
    (fun _ hx => hx.2.2.le.trans (by norm_num)) hq hs hmaps
  obtain ⟨P,hP,hPQ,hPQ',_,hG',T,hT,hT',_,hsec⟩ :=
    hselect e he he' _ _ _ hG hA hB (hmeas.1.trans hα) (hmeas.2.trans hβ) hest
  exact ⟨P,hP,hPQ,hPQ',hG',T,hT,hT',hsec⟩

end Elastic
