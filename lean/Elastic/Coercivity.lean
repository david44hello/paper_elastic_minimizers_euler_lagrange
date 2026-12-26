-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Reduction

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

/-- Continuity on the unit ball and homogeneity of order two. -/
theorem cof_quadratic : ∃ M : ℝ, 0 < M ∧ ∀ A : Mat 3, ‖cof A‖ ≤ M * ‖A‖ ^ 2 := by
  have hc : Continuous (cof (n := 3)) := continuous_id.matrix_adjugate.matrix_transpose
  obtain ⟨M,hM⟩ := image_norm_bound hc 1
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro A
  by_cases ha : A = 0
  · simp [ha, cof, Matrix.adjugate_zero]
  have hn : ‖‖A‖⁻¹ • A‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  have h := (hM _ hn.le).trans (le_max_right (1:ℝ) M)
  rw [cof, Matrix.adjugate_smul, Matrix.transpose_smul, norm_smul, Fintype.card_fin,
    Real.norm_of_nonneg (by positivity)] at h
  change (‖A‖⁻¹) ^ 2 * ‖cof A‖ ≤ max 1 M at h
  rw [inv_pow, ← div_eq_inv_mul] at h
  exact (div_le_iff₀ (by positivity : 0 < ‖A‖ ^ 2)).mp h

theorem ball_growth {p q s : ℝ} {W : Density 3} (hp : 3 < p) (hg : W2 W p q s) :
    ballBound W := by
  obtain ⟨M,hM,hb⟩ := cof_quadratic
  obtain ⟨c,C,hc,_,hl⟩ := hg
  let D := 1 + M ^ (3/2 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨c/D,C+c,by positivity,?_⟩
  intro A hd
  have hpow (r : ℝ) (h0 : 0 < r) (hr : r ≤ p) : ‖A‖ ^ r ≤ 1 + ‖A‖ ^ p := by
    rcases le_total ‖A‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg A) h h0.le).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h hr).trans (le_add_of_nonneg_left zero_le_one)
  have h2 := hpow 2 (by norm_num) (by linarith)
  rw [Real.rpow_two] at h2
  have hco : ‖cof A‖ ^ (3/2 : ℝ) ≤ M ^ (3/2 : ℝ) * (1 + ‖A‖ ^ p) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (hb A) (by norm_num : (0:ℝ) ≤ 3/2)).trans ?_
    rw [Real.mul_rpow hM.le (sq_nonneg _), ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
      show (2:ℝ)*(3/2) = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left (hpow 3 (by norm_num) hp.le) (by positivity)
  have ht : ‖A‖ ^ 2 + ‖cof A‖ ^ (3/2 : ℝ) ≤ D * (1 + ‖A‖ ^ p) := by
    unfold D
    rw [add_mul, one_mul]
    exact add_le_add h2 hco
  have h' := mul_le_mul_of_nonneg_left ht (div_pos hc hD).le
  rw [← mul_assoc, div_mul_cancel₀ _ hD.ne'] at h'
  have hh : c * ‖A‖ ^ p - C ≤ (W A).toReal := by
    refine le_trans ?_ (hl A hd).1
    gcongr
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  linarith

end Elastic
