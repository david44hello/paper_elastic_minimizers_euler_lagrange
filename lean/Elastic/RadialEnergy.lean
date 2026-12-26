-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- The power that bounds the derivative and the cofactor is integrable at zero
when `p (1 - b) < 1`. -/
theorem integrableOn_stretch_rpow {p b R : ℝ} (hpb : p * (1 - b) < 1) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => (r ^ (b - 1)) ^ p) (Ioo 0 R) := by
  have hf1 : IntegrableOn (fun r : ℝ => r ^ ((b - 1) * p)) (Ioo 0 R) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR,
      show (b - 1) * p = -(p * (1 - b)) by ring]
    linarith
  exact hf1.congr_fun (fun r hr => Real.rpow_mul hr.1.le (b - 1) p) measurableSet_Ioo

/-- The negative power of the determinant is integrable at zero
when `s (2 b - 1) < 1`. -/
theorem integrableOn_det_rpow {s b R : ℝ} (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => (r ^ (2 * b - 1)) ^ (-s)) (Ioo 0 R) := by
  have hf2 : IntegrableOn (fun r : ℝ => r ^ ((2 * b - 1) * (-s))) (Ioo 0 R) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR,
      show (2 * b - 1) * (-s) = -(s * (2 * b - 1)) by ring]
    linarith
  exact hf2.congr_fun (fun r hr => Real.rpow_mul hr.1.le (2 * b - 1) (-s)) measurableSet_Ioo

/-- For each admissible pair p, s from Proposition 4.1, a common choice of b
makes both singular powers of the inside-out map integrable. -/
theorem sector_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s) (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 1 / 2 < b ∧ p * (1 - b) < 1 ∧ s * (2*b - 1) < 1 ∧
      ∀ R : ℝ, 0 < R →
        IntegrableOn (fun r : ℝ => (r ^ (b - 1)) ^ p) (Ioo 0 R) ∧
        IntegrableOn (fun r : ℝ => (r ^ (2*b - 1)) ^ (-s)) (Ioo 0 R) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp0
  have h_lt_one : 1 - 1 / p < 1 := by linarith
  have h_inv_ineq : 1 - 2 * (1 / p) < 1 / s := by
    have h_eq : (p - 2) / p = 1 - 2 * (1 / p) := by
      rw [sub_div, div_self (ne_of_gt hp0), div_eq_mul_one_div (2 : ℝ) p]
    rw [← h_eq, div_lt_div_iff₀ hp0 hs, one_mul, mul_comm]
    exact (lt_div_iff₀ hp2).mp hr
  have h_lt_upper : 1 - 1 / p < (1 + 1 / s) / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      show (1 - 1 / p) * 2 = 2 - 2 * (1 / p) by ring]
    linarith
  obtain ⟨b, hb_low, hb_high⟩ := exists_between (lt_min h_lt_one h_lt_upper)
  obtain ⟨hb1, hbs⟩ := lt_min_iff.mp hb_high
  have h1p_lt_half : 1 / p < 1 / 2 :=
    div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by linarith)
  have hb_half : 1 / 2 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hpb : p * (1 - b) < 1 := by
    rw [← lt_div_iff₀' hp0]
    linarith
  have hbs2 : 2 * b < 1 + 1 / s := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp hbs
  have hsb : s * (2 * b - 1) < 1 := by
    rw [← lt_div_iff₀' hs]
    linarith
  exact ⟨b, hb0, hb1, hb_half, hpb, hsb, fun R hR =>
    ⟨integrableOn_stretch_rpow hpb hR, integrableOn_det_rpow hsb hR⟩⟩

end Elastic
