-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Blowup
public import Elastic.Levels
public import Elastic.Stress

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

theorem frob_le_sum {n : ℕ} (A : Mat n) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  refine (Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg
    (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)).trans ?_
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)

theorem local_norm_finite {n : ℕ} {U K : Set (Space n)} {F : Space n → Mat n}
    (h : locallyL1 U F) (hK : K ⊆ U) (hc : IsCompact K) :
    (∫⁻ x in K, ENNReal.ofReal ‖F x‖) < ∞ := by
  have hi : Integrable (fun x => ∑ i, ∑ j, ‖F x i j‖) (volume.restrict K) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((h i j).integrableOn_compact_subset hK hc).norm))
  exact lt_of_le_of_lt (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (frob_le_sum (F x))))
    ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi.hasFiniteIntegral)

theorem subcritical_power {p : ℝ} (hp : 2 < p) (x : ℝ) (hx : 0 ≤ x) :
    x ^ (p-1) ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h (by linarith : 0 ≤ p-1)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : p-1 ≤ p)).trans
      (le_add_of_nonneg_left zero_le_one)

theorem stress_rhs_finite {p : ℝ} {y : Field 2} (hy : positiveSquare p y)
    {F : Space 2 → Mat 2} (h : locallyL1 square F)
    {K : Set (Space 2)} (hK : K ⊆ square) (hc : IsCompact K) :
    (∫⁻ x in K, ENNReal.ofReal ‖F x‖ + ENNReal.ofReal p *
      (1 + ENNReal.ofReal ‖y.grad x‖ ^ p)) < ∞ := by
  have hnorm : AEMeasurable (fun x => ‖y.grad x‖) (volume.restrict K) :=
    hy.2.1.2.1.aestronglyMeasurable.norm.aemeasurable.mono_measure
      (Measure.restrict_mono hK le_rfl)
  have hm : AEMeasurable (fun x => ENNReal.ofReal p * (1 + ENNReal.ofReal ‖y.grad x‖ ^ p))
      (volume.restrict K) :=
    aemeasurable_const.mul (aemeasurable_const.add (hnorm.ennreal_ofReal.pow_const p))
  rw [lintegral_add_right' _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, setLIntegral_const, one_mul]
  exact ENNReal.add_lt_top.mpr ⟨local_norm_finite h hK hc,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
      ⟨hc.measure_lt_top, (lintegral_mono_set hK).trans_lt hy.2.2.1⟩)⟩

theorem stress_dominates {p s : ℝ} (hp : 2 < p) (hs : 0 < s)
    (A : Mat 2) (hd : 0 < A.det) :
    ENNReal.ofReal s * (ENNReal.ofReal A.det ^ (-(s+1)) * ENNReal.ofReal ‖A‖) ≤
    ENNReal.ofReal ‖stress (planeDensity p s) A‖ +
      ENNReal.ofReal p * (1 + ENNReal.ofReal ‖A‖ ^ p) := by
  have hp' : 0 < p := by linarith
  rw [ENNReal.ofReal_rpow_of_pos hd,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg A) hp'.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hs.le,
      ← mul_assoc, show -(s+1) = -s-1 by ring]
  refine (ENNReal.ofReal_le_ofReal (stress_lower hp hs A hd)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_)
  rw [ENNReal.ofReal_mul hp'.le]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal
    (subcritical_power hp _ (norm_nonneg A))).trans (by
      simpa only [ENNReal.ofReal_one] using
        (ENNReal.ofReal_add_le (p := 1) (q := ‖A‖ ^ p)))) _

theorem plane_stress (degree : Published.degreePlane) (coarea : Published.coareaPlane)
    {p s : ℝ} (hp : 2 < p) (hs : 0 < s) {y : Field 2}
    (hy : admissible square datum (planeDensity p s) y) (hz : positiveSquare p comparison) :
    ¬ locallyL1 square (fun x => stress (planeDensity p s) (y.grad x)) := by
  intro h
  have hpos := positive_of_admissible hp hy
  have hK := core_inside hy.2.1
  have hc := core_compact hy.1
  have hdiv := plane_blowup degree coarea hp hs hpos hy.2.1 hz hK hc
    (level_long hy.1 hy.2.1)
  have hfin := stress_rhs_finite hpos h hK hc
  have hb : (∫⁻ x in core y, ENNReal.ofReal s *
      (volumeJac y x ^ (-(s+1)) * ENNReal.ofReal ‖y.grad x‖)) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK hpos.2.2.2] with x hx
    exact stress_dominates hp hs (y.grad x) hx
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdiv,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs).ne'] at hb
  exact lt_irrefl _ hb

end Elastic
