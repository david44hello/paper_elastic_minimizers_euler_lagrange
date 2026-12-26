-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- Scale.lean - the radial scale k in Proposition 4.1, Step 2.
-- version 0.10 - Construction through the inverse function, smoothness, positive derivative.
public import Elastic.Definitions
public import Elastic.InsideOut

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff

namespace Elastic

/-! ### The inverse of the scale

Let `p > 1` and let `χ` be a radial cutoff. The function `h(x) = χ(x) x^p + (1 - χ(x)) x` for
`x ≥ 0`, extended by `h(x) = x` for `x ≤ 0`, is an increasing bijection of the line. It equals
`x^p` near `0` on the right, and it equals `x` for `x ≥ 1/2`. -/

/-- `h(x) = x + χ(x) (x₊^p - x₊)`, where `x₊ = max x 0`. -/
def scaleInv (χ : ℝ → ℝ) (p x : ℝ) : ℝ := x + χ x * (max x 0 ^ p - max x 0)

section Inverse

variable {χ : ℝ → ℝ} {p x : ℝ}

theorem scaleInv_of_nonpos (hp : 1 < p) (hx : x ≤ 0) : scaleInv χ p x = x := by
  rw [scaleInv, max_eq_right hx, Real.zero_rpow (by linarith)]
  ring

theorem scaleInv_of_nonneg (hx : 0 ≤ x) : scaleInv χ p x = x + χ x * (x ^ p - x) := by
  rw [scaleInv, max_eq_left hx]

theorem scaleInv_of_half_le (hχ : RadialCutoff χ) (hx : 1 / 2 ≤ x) : scaleInv χ p x = x := by
  rw [scaleInv, hχ.zero x hx, zero_mul, add_zero]

theorem scaleInv_of_eq_one (hx : 0 ≤ x) (h1 : χ x = 1) : scaleInv χ p x = x ^ p := by
  rw [scaleInv_of_nonneg hx, h1]
  ring

theorem continuous_scaleInv (hχ : RadialCutoff χ) (hp : 1 < p) : Continuous (scaleInv χ p) := by
  have h1 : Continuous fun x : ℝ => max x 0 := continuous_id.max continuous_const
  have h2 : Continuous fun x : ℝ => max x 0 ^ p := h1.rpow_const fun _ => Or.inr (by linarith)
  exact continuous_id.add (hχ.smooth.continuous.mul (h2.sub h1))

theorem scaleInv_eventuallyEq (hx : 0 < x) :
    scaleInv χ p =ᶠ[𝓝 x] fun y => y + χ y * (y ^ p - y) := by
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact scaleInv_of_nonneg (mem_Ioi.1 hy).le

theorem contDiffAt_scaleInv (hχ : RadialCutoff χ) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (scaleInv χ p) x := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (scaleInv_eventuallyEq hx)
  exact contDiffAt_id.add (hχ.smooth.contDiffAt.mul
    ((Real.contDiffAt_rpow_const_of_ne hx.ne').sub contDiffAt_id))

theorem hasDerivAt_scaleInv (hχ : RadialCutoff χ) (hx : 0 < x) :
    HasDerivAt (scaleInv χ p)
      (1 + (deriv χ x * (x ^ p - x) + χ x * (p * x ^ (p - 1) - 1))) x := by
  refine HasDerivAt.congr_of_eventuallyEq ?_ (scaleInv_eventuallyEq hx)
  have h1 : HasDerivAt χ (deriv χ x) x :=
    (hχ.smooth.differentiable (by simp) x).hasDerivAt
  exact (hasDerivAt_id x).add
    (h1.mul ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).sub (hasDerivAt_id x)))

/-- The derivative is `χ p x^(p-1) + (1 - χ) + χ' (x^p - x)`. The last term is nonnegative, since
`χ' ≤ 0` and `x^p ≤ x` where `χ' ≠ 0`. The sum of the first two is positive. -/
theorem deriv_scaleInv_pos (hχ : RadialCutoff χ) (hp : 1 < p) (hx : 0 < x) :
    0 < deriv (scaleInv χ p) x := by
  rw [(hasDerivAt_scaleInv hχ hx).deriv]
  have h1 : 0 ≤ deriv χ x * (x ^ p - x) := by
    rcases le_or_gt x (1 / 2) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos hχ.antitone.deriv_nonpos
        (sub_nonpos.2 (Real.rpow_le_self_of_le_one hx.le (by linarith) hp.le))
    · have h2 : χ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h] with y hy
        exact hχ.zero y (mem_Ioi.1 hy).le
      rw [h2.deriv_eq, deriv_const, zero_mul]
  have h3 : 0 < p * x ^ (p - 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)
  have h4 := hχ.nonneg x
  have h5 : χ x ≤ 1 := hχ.le_one hx.le
  have h6 : 0 < χ x * (p * x ^ (p - 1)) + (1 - χ x) := by
    rcases h4.eq_or_lt with h | h
    · rw [← h]; norm_num
    · exact add_pos_of_pos_of_nonneg (mul_pos h h3) (sub_nonneg.2 h5)
  linarith

theorem strictMono_scaleInv (hχ : RadialCutoff χ) (hp : 1 < p) : StrictMono (scaleInv χ p) := by
  refine StrictMonoOn.Iic_union_Ici (a := 0) ?_ ?_
  · intro x hx y hy hxy
    rwa [scaleInv_of_nonpos hp hx, scaleInv_of_nonpos hp hy]
  · refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_scaleInv hχ hp).continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    exact deriv_scaleInv_pos hχ hp hx

theorem surjective_scaleInv (hχ : RadialCutoff χ) (hp : 1 < p) :
    Function.Surjective (scaleInv χ p) := by
  intro y
  refine mem_range_of_exists_le_of_exists_ge (continuous_scaleInv hχ hp) ⟨min y 0, ?_⟩
    ⟨max y (1 / 2), ?_⟩
  · rw [scaleInv_of_nonpos hp (min_le_right _ _)]
    exact min_le_left _ _
  · rw [scaleInv_of_half_le hχ (le_max_right _ _)]
    exact le_max_left _ _

/-- The function `h` as an increasing bijection of the line. -/
def scaleIso (hχ : RadialCutoff χ) (hp : 1 < p) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (scaleInv χ p) (strictMono_scaleInv hχ hp)
    (surjective_scaleInv hχ hp)

theorem scaleIso_apply (hχ : RadialCutoff χ) (hp : 1 < p) (x : ℝ) :
    scaleIso hχ hp x = scaleInv χ p x := rfl

theorem scaleIso_symm_eq (hχ : RadialCutoff χ) (hp : 1 < p) {x y : ℝ} (h : scaleInv χ p y = x) :
    (scaleIso hχ hp).symm x = y := by
  rw [OrderIso.symm_apply_eq, scaleIso_apply, h]

theorem scaleIso_symm_zero (hχ : RadialCutoff χ) (hp : 1 < p) : (scaleIso hχ hp).symm 0 = 0 :=
  scaleIso_symm_eq hχ hp (scaleInv_of_nonpos hp le_rfl)

theorem scaleIso_symm_pos (hχ : RadialCutoff χ) (hp : 1 < p) (hx : 0 < x) :
    0 < (scaleIso hχ hp).symm x := by
  have h := (scaleIso hχ hp).symm.strictMono hx
  rwa [scaleIso_symm_zero] at h

/-- By the inverse function theorem, the inverse of `h` is smooth on the positive half-line. -/
theorem contDiffAt_scaleIso_symm (hχ : RadialCutoff χ) (hp : 1 < p) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (scaleIso hχ hp).symm x := by
  have h0 := scaleIso_symm_pos hχ hp hx
  have hd := deriv_scaleInv_pos hχ hp h0
  exact (scaleIso hχ hp).toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv hd.ne'
    (mem_univ x) (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt
    (contDiffAt_scaleInv hχ h0)

theorem deriv_scaleIso_symm_pos (hχ : RadialCutoff χ) (hp : 1 < p) (hx : 0 < x) :
    0 < deriv (scaleIso hχ hp).symm x := by
  have hd := deriv_scaleInv_pos hχ hp (scaleIso_symm_pos hχ hp hx)
  have h := HasDerivAt.of_local_left_inverse (a := x)
    (scaleIso hχ hp).symm.continuous.continuousAt
    (differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt hd.ne'
    (Eventually.of_forall fun y => (scaleIso hχ hp).apply_symm_apply y)
  rw [h.deriv]
  exact inv_pos.2 hd

end Inverse

/-! ### The scale -/

/-- Proposition 4.1, Step 2: the radial scale. For `0 < b < 1` there is a continuous function `k`
with `k(0) = 0` that maps `[0,1]` to itself and is strictly increasing there. It is smooth with
`k' > 0` at every `x > 0`. It equals `x` for `x ≥ 1/2`, and it equals `x^b` on an interval `[0,ε]`
with `ε < 1/2` and `ε^b < 1/2`. For every `0 < η < 1/2` it is a radial scale on `[0,1-η]`. -/
theorem exists_radialScale {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ k : ℝ → ℝ, Continuous k ∧ k 0 = 0 ∧ StrictMonoOn k (Icc 0 1) ∧
      MapsTo k (Icc 0 1) (Icc 0 1) ∧
      (∀ x, 0 < x → ContDiffAt ℝ ∞ k x ∧ 0 < deriv k x) ∧
      (∀ x, 1 / 2 ≤ x → k x = x) ∧
      (∃ ε, 0 < ε ∧ ε < 1 / 2 ∧ ε ^ b < 1 / 2 ∧ ∀ x ∈ Icc 0 ε, k x = x ^ b) ∧
      ∀ η, 0 < η → η < 1 / 2 → InsideOut.IsRadialScale k (1 - η) := by
  obtain ⟨χ, hχ⟩ := radialCutoff_exists
  have hp : 1 < b⁻¹ := (one_lt_inv₀ hb0).2 hb1
  have hmono : StrictMono (scaleIso hχ hp).symm := (scaleIso hχ hp).symm.strictMono
  have hcont : Continuous (scaleIso hχ hp).symm := (scaleIso hχ hp).symm.continuous
  have hzero := scaleIso_symm_zero hχ hp
  have hhalf : ∀ x, 1 / 2 ≤ x → (scaleIso hχ hp).symm x = x := fun x hx =>
    scaleIso_symm_eq hχ hp (scaleInv_of_half_le hχ hx)
  refine ⟨(scaleIso hχ hp).symm, hcont, hzero, hmono.strictMonoOn _, ?_, fun x hx =>
    ⟨contDiffAt_scaleIso_symm hχ hp hx, deriv_scaleIso_symm_pos hχ hp hx⟩, hhalf, ?_, ?_⟩
  · intro x hx
    have h0 := hmono.monotone hx.1
    have h1 := hmono.monotone hx.2
    rw [hzero] at h0
    rw [hhalf 1 (by norm_num)] at h1
    exact ⟨h0, h1⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hχ.one
    have ha0 : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    have haδ : min (δ / 2) (1 / 4) < δ := (min_le_left _ _).trans_lt (by linarith)
    have ha4 : min (δ / 2) (1 / 4) ≤ 1 / 4 := min_le_right _ _
    generalize min (δ / 2) (1 / 4) = a at ha0 haδ ha4
    have hab : (a ^ b⁻¹) ^ b = a := Real.rpow_inv_rpow ha0.le hb0.ne'
    refine ⟨a ^ b⁻¹, Real.rpow_pos_of_pos ha0 _, ?_, ?_, ?_⟩
    · exact (Real.rpow_le_self_of_le_one ha0.le (by linarith) hp.le).trans_lt (by linarith)
    · rw [hab]; linarith
    · intro x hx
      have h0 : 0 ≤ x ^ b := Real.rpow_nonneg hx.1 b
      have h1 : x ^ b ≤ a := (Real.rpow_le_rpow hx.1 hx.2 hb0.le).trans_eq hab
      refine scaleIso_symm_eq hχ hp ?_
      rw [scaleInv_of_eq_one h0 (hball ?_), Real.rpow_rpow_inv hx.1 hb0.ne']
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      linarith
  · intro η _ hη
    exact ⟨hcont.continuousOn, hmono.strictMonoOn _, hzero, hhalf _ (by linarith)⟩

end Elastic
