-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Levels

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

theorem square_coords : square =
    (fun x : Space 2 => (x 0, x 1)) ⁻¹' (Ioo (-1) 1 ×ˢ Ioo (-1) 1) := by
  ext x
  simp [square, abs_lt]

theorem singular_integrable {s : ℝ} (hs : s < 1/2) :
    IntegrableOn (fun t : ℝ => (t ^ 2) ^ (-s)) (Ioo (-1) 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ ((-2*s : ℝ) : ℂ)) volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_cpow' (by simp; linarith)
  have hh := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp hi
  refine IntegrableOn.congr_fun (IntegrableOn.mono_set hh.norm Ioo_subset_Ioc_self) ?_ measurableSet_Ioo
  intro t _
  dsimp
  rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
    show -2*s = (2:ℝ)*(-s) by ring, Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]

theorem comparison_singular {s : ℝ} (hs : s < 1/2) :
    (∫⁻ x in square, ENNReal.ofReal (((x 0) ^ 2) ^ (-s))) < ∞ := by
  let f := fun z : ℝ × ℝ => ENNReal.ofReal ((z.1 ^ 2) ^ (-s))
  have hf : Measurable f := by unfold f; fun_prop
  rw [square_coords]
  refine (coordinates.setLIntegral_comp_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo) hf).trans_lt ?_
  rw [setLIntegral_prod f hf.aemeasurable]
  simp only [f, setLIntegral_const]
  rw [lintegral_mul_const' _ _ (measure_Ioo_lt_top.ne)]
  exact ENNReal.mul_lt_top
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt
      (singular_integrable hs).hasFiniteIntegral) measure_Ioo_lt_top

theorem comparison_pos : ∀ᵐ x ∂volume.restrict square, 0 < (comparison.grad x).det := by
  have hnull : ((volume : Measure ℝ).prod volume) ({0} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.prod_prod]; simp
  have hpre := coordinates.measure_preimage (measurableSet_singleton (0:ℝ) |>.prod
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set ℝ))).nullMeasurableSet
  apply ae_restrict_of_ae
  rw [ae_iff]
  refine measure_mono_null ?_ (hpre.trans hnull)
  intro x hx
  rw [mem_ofPred_eq, comparison_det] at hx
  exact ⟨show x 0 = 0 by by_contra hn; exact hx (sq_pos_of_ne_zero hn), mem_univ _⟩

theorem comparison_energy {p s : ℝ} (hp : 2 < p) (hs : s < 1/2) :
    energy square (planeDensity p s) comparison < ∞ := by
  have hc : Continuous (fun x : Space 2 => ‖comparison.grad x‖ ^ p) := by
    have hg : Continuous comparison.grad := by
      unfold comparison
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
    exact hg.norm.rpow_const (fun _ => Or.inr (by linarith))
  have hi : IntegrableOn (fun x => ‖comparison.grad x‖ ^ p) square :=
    (hc.continuousOn.integrableOn_compact compact_square).mono_set subset_closure
  have hb : (∫⁻ x in square, ENNReal.ofReal (‖comparison.grad x‖ ^ p)) < ∞ :=
    (lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral
  have hfin := ENNReal.add_lt_top.mpr ⟨hb, comparison_singular hs⟩
  rw [← lintegral_add_left hc.measurable.ennreal_ofReal] at hfin
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [comparison_pos] with x hx
  rw [planeDensity, ite_eq_left hx, comparison_det]
  exact ENNReal.ofReal_add_le

theorem comparison_admissible {p s : ℝ} (hp : 2 < p) (hs : s < 1/2)
    (hw : sobolev square 1 comparison) :
    admissible square datum (planeDensity p s) comparison :=
  ⟨datum_continuous.continuousOn, fun _ _ => rfl, hw, comparison_energy hp hs⟩

theorem plane_attained (ball : Published.ballPlane) {p s : ℝ} (hp : 2 < p)
    (hs : 0 < s) (hs' : s < 1/2) (hw : sobolev square 1 comparison) :
    attained square datum (planeDensity p s) :=
  ball p s hp hs datum datum_continuous.continuousOn ⟨comparison, comparison_admissible hp hs' hw⟩

end Elastic
