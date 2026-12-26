-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module

public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The function `-8 z²` on the unit circle has no continuous logarithm. -/
theorem no_log_square (m : Circle → ℂ) (hm : Continuous m)
    (hexp : ∀ z : Circle, Complex.exp (m z) = -8 * (z : ℂ) ^ 2) : False := by
  let g : ℝ → ℂ := fun θ => m (Circle.exp θ) - 2 * (θ * Complex.I)
  have hg : Continuous g := by
    have h1 : Continuous fun θ : ℝ => m (Circle.exp θ) := hm.comp Circle.exp.continuous
    exact h1.sub (by fun_prop)
  have hval : ∀ θ : ℝ, Complex.exp (g θ) = -8 := by
    intro θ
    have h2 : Complex.exp (2 * (θ * Complex.I)) = Complex.exp (θ * Complex.I) ^ 2 := by
      rw [← Complex.exp_natCast_mul]
      norm_num
    have hne : Complex.exp (θ * Complex.I) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    simp only [g]
    rw [Complex.exp_sub, hexp, h2, Circle.coe_exp]
    field_simp
  have hconst := Complex.isCoveringMap_exp.const_of_comp hg
    (fun a a' => Subtype.ext ((hval a).trans (hval a').symm)) 0 (2 * Real.pi)
  have hper : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  simp only [g, hper] at hconst
  have him := congrArg Complex.im hconst
  simp at him
  linarith [Real.pi_pos]

/-- A nowhere vanishing homotopy on the circle which ends at a constant has a continuous
logarithm at its start. -/
theorem exists_log_start (F : unitInterval × Circle → ℂ) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) (c : ℂ) (hc : ∀ z : Circle, F (1, z) = c) :
    ∃ l : Circle → ℂ, Continuous l ∧ ∀ z, Complex.exp (l z) = F (0, z) := by
  have hc0 : c ≠ 0 := hc 1 ▸ hne (1, 1)
  let H : C(unitInterval × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F (unitInterval.symm p.1, p.2), hne _⟩, by fun_prop⟩
  have H0 : ∀ z : Circle, H (0, z) =
      (fun w : ℂ => (⟨_, w.exp_ne_zero⟩ : {z : ℂ // z ≠ 0}))
        (ContinuousMap.const Circle (Complex.log c) z) := by
    intro z
    apply Subtype.ext
    simp [H, hc, Complex.exp_log hc0]
  let L := Complex.isCoveringMap_exp.liftHomotopy H (ContinuousMap.const Circle (Complex.log c)) H0
  refine ⟨fun z => L (1, z), by fun_prop, fun z => ?_⟩
  have h := congrArg Subtype.val (congrFun
    (Complex.isCoveringMap_exp.liftHomotopy_lifts H
      (ContinuousMap.const Circle (Complex.log c)) H0) (1, z))
  simpa [H, L] using h

/-- A nowhere vanishing homotopy on the circle cannot join a small perturbation of `-8 z²`
to a constant. -/
theorem no_homotopy_square (F : unitInterval × Circle → ℂ) (hF : Continuous F)
    (hne : ∀ p, F p ≠ 0) (c : ℂ) (hc : ∀ z : Circle, F (1, z) = c)
    (hnear : ∀ z : Circle, ‖F (0, z) - -8 * (z : ℂ) ^ 2‖ < 8) : False := by
  obtain ⟨l, hl, hexp⟩ := exists_log_start F hF hne c hc
  have hz : ∀ z : Circle, -8 * (z : ℂ) ^ 2 ≠ 0 := fun z =>
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Circle.coe_ne_zero z))
  let q : Circle → ℂ := fun z => F (0, z) / (-8 * (z : ℂ) ^ 2)
  have hq : Continuous q := by
    refine Continuous.div (by fun_prop) (by fun_prop) hz
  have hslit : ∀ z, q z ∈ Complex.slitPlane := by
    intro z
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball, dist_eq_norm]
    have heq : q z - 1 = (F (0, z) - -8 * (z : ℂ) ^ 2) / (-8 * (z : ℂ) ^ 2) := by
      simp only [q]
      rw [sub_div, div_self (hz z)]
    have hn : ‖-8 * (z : ℂ) ^ 2‖ = 8 := by simp
    rw [heq, norm_div, hn, div_lt_one (by norm_num)]
    exact hnear z
  refine no_log_square (fun z => l z - Complex.log (q z))
    (hl.sub (hq.clog hslit)) fun z => ?_
  rw [Complex.exp_sub, hexp, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z))]
  exact div_div_cancel₀ (hne _)

/-- The winding obstruction when `v + 1/2 + b` is the large factor on the initial circle. -/
theorem puncture_winding_of_large (v b : unitInterval × Circle → ℂ)
    (hv : Continuous v) (hb : Continuous b)
    (hv0 : ∀ z : Circle, v (0, z) = -((z : ℂ) / (1 / 2 : ℂ)) ^ 2)
    (v₁ b₁ : ℂ) (hv1 : ∀ z : Circle, v (1, z) = v₁) (hb1 : ∀ z : Circle, b (1, z) = b₁)
    (hcurve : ∀ p, b p ^ 2 = v p ^ 2 + v p + 1)
    (hlarge : ∀ z : Circle, 1 < ‖v (0, z) + 1 / 2 + b (0, z)‖) : False := by
  have hprod : ∀ p, (v p + 1 / 2 + b p) * (v p + 1 / 2 - b p) = -3 / 4 := by
    intro p
    linear_combination -hcurve p
  refine no_homotopy_square (fun p => v p + 1 / 2 + b p) (by fun_prop) ?_
    (v₁ + 1 / 2 + b₁) (fun z => by simp only [hv1, hb1]) ?_
  · intro p hp
    have h := hprod p
    rw [show v p + 1 / 2 + b p = 0 from hp, zero_mul] at h
    norm_num at h
  · intro z
    have hn := congrArg norm (hprod (0, z))
    rw [norm_mul] at hn
    have h34 : ‖(-3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [h34] at hn
    have hsmall : ‖v (0, z) + 1 / 2 - b (0, z)‖ < 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith [hlarge z]
    have heq : v (0, z) + 1 / 2 + b (0, z) - -8 * (z : ℂ) ^ 2 =
        1 - (v (0, z) + 1 / 2 - b (0, z)) := by
      rw [hv0]
      ring
    change ‖v (0, z) + 1 / 2 + b (0, z) - -8 * (z : ℂ) ^ 2‖ < 8
    rw [heq]
    calc _ ≤ ‖(1 : ℂ)‖ + ‖v (0, z) + 1 / 2 - b (0, z)‖ := norm_sub_le _ _
      _ < 8 := by rw [norm_one]; linarith

/-- On the double cover `b² = v² + v + 1`, the circle `v = -(z / (1/2))²` cannot be contracted. -/
theorem puncture_winding (v b : unitInterval × Circle → ℂ)
    (hv : Continuous v) (hb : Continuous b)
    (hv0 : ∀ z : Circle, v (0, z) = -((z : ℂ) / (1 / 2 : ℂ)) ^ 2)
    (v₁ b₁ : ℂ) (hv1 : ∀ z : Circle, v (1, z) = v₁) (hb1 : ∀ z : Circle, b (1, z) = b₁)
    (hcurve : ∀ p, b p ^ 2 = v p ^ 2 + v p + 1) : False := by
  have hprod : ∀ z : Circle,
      ‖v (0, z) + 1 / 2 + b (0, z)‖ * ‖v (0, z) + 1 / 2 - b (0, z)‖ = 3 / 4 := by
    intro z
    have h : (v (0, z) + 1 / 2 + b (0, z)) * (v (0, z) + 1 / 2 - b (0, z)) = -3 / 4 := by
      linear_combination -hcurve (0, z)
    rw [← norm_mul, h]
    norm_num
  have hsum : ∀ z : Circle,
      7 ≤ ‖v (0, z) + 1 / 2 + b (0, z)‖ + ‖v (0, z) + 1 / 2 - b (0, z)‖ := by
    intro z
    have h8 : ‖2 * v (0, z)‖ = 8 := by
      rw [hv0]
      simp
      norm_num
    have heq : 2 * v (0, z) =
        (v (0, z) + 1 / 2 + b (0, z)) + (v (0, z) + 1 / 2 - b (0, z)) - 1 := by ring
    have h1 := norm_sub_le
      ((v (0, z) + 1 / 2 + b (0, z)) + (v (0, z) + 1 / 2 - b (0, z))) (1 : ℂ)
    have h2 := norm_add_le (v (0, z) + 1 / 2 + b (0, z)) (v (0, z) + 1 / 2 - b (0, z))
    rw [← heq, h8, norm_one] at h1
    linarith
  by_cases hall : ∀ z : Circle, 1 < ‖v (0, z) + 1 / 2 + b (0, z)‖
  · exact puncture_winding_of_large v b hv hb hv0 v₁ b₁ hv1 hb1 hcurve hall
  · push Not at hall
    refine puncture_winding_of_large v (fun p => -b p) hv hb.neg hv0 v₁ (-b₁) hv1
      (fun z => by rw [hb1]) (fun p => by rw [neg_sq]; exact hcurve p) fun z => ?_
    rw [← sub_eq_add_neg]
    have hle : ‖v (0, z) + 1 / 2 + b (0, z)‖ < 1 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge
        (f := fun w : Circle => ‖v (0, w) + 1 / 2 + b (0, w)‖) (by fun_prop) hall ⟨z, hcon⟩
      have h1 := hprod w
      have h2 := hsum w
      simp only at hw
      rw [hw] at h1 h2
      linarith
    linarith [hsum z]

end Elastic
