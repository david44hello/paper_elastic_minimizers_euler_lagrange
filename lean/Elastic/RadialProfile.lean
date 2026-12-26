-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- RadialProfile.lean - the smoothed radial function in Proposition 4.1, Step 2.
-- version 0.10 - Averages, estimates, smoothness and the radial derivative bound.
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff
namespace Elastic

/-- The averaging kernel `η₁`: smooth, nonnegative, of compact support and integral one. -/
structure RadialKernel (η : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  compact : HasCompactSupport η
  nonneg : ∀ t, 0 ≤ η t
  integral : ∫ t, η t = 1

/-- The cutoff `χ`: smooth, nonincreasing, one near zero and zero from one half on. -/
structure RadialCutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  antitone : Antitone χ
  one : ∀ᶠ ρ in 𝓝 (0 : ℝ), χ ρ = 1
  zero : ∀ ρ, 1 / 2 ≤ ρ → χ ρ = 0

/-- `r₁(ρ,θ) = ∫ η(τ) r_H(θ - κρτ) dτ`. -/
def radialSmooth (η rH : ℝ → ℝ) (κ ρ θ : ℝ) : ℝ := ∫ τ, η τ * rH (θ - κ * ρ * τ)

/-- `r = m + χ(ρ) (r₁ - m)`. -/
def radialProfile (η rH χ : ℝ → ℝ) (m κ ρ θ : ℝ) : ℝ :=
  m + χ ρ * (radialSmooth η rH κ ρ θ - m)

/-- The first absolute moment of the kernel. -/
def radialMoment (η : ℝ → ℝ) : ℝ := ∫ τ, |τ| * η τ

theorem radialKernel_exists : ∃ η, RadialKernel η := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    b.nonneg_normed, b.integral_normed⟩

theorem radialCutoff_exists : ∃ χ, RadialCutoff χ := by
  refine ⟨fun ρ => Real.smoothTransition (2 - 4 * ρ), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (by fun_prop)
  · intro a b hab
    exact Real.smoothTransition.monotone (by linarith)
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with ρ hρ
    exact Real.smoothTransition.one_of_one_le (by have := mem_Iio.1 hρ; linarith)
  · intro ρ hρ
    exact Real.smoothTransition.zero_of_nonpos (by linarith)

section Smooth

variable {η rH χ : ℝ → ℝ} {L : ℝ≥0} {m κ : ℝ}

theorem RadialKernel.integrable_mul (hη : RadialKernel η) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun τ => η τ * f τ) :=
  (hη.smooth.continuous.mul hf).integrable_of_hasCompactSupport hη.compact.mul_right

theorem RadialKernel.integrable (hη : RadialKernel η) : Integrable η :=
  hη.smooth.continuous.integrable_of_hasCompactSupport hη.compact

theorem RadialKernel.integrable_moment (hη : RadialKernel η) :
    Integrable (fun τ => |τ| * η τ) := by
  simpa only [mul_comm] using hη.integrable_mul continuous_abs

theorem radialMoment_nonneg (hη : RadialKernel η) : 0 ≤ radialMoment η :=
  integral_nonneg fun τ => mul_nonneg (abs_nonneg τ) (hη.nonneg τ)

theorem radialSmooth_zero (hη : RadialKernel η) (θ : ℝ) : radialSmooth η rH κ 0 θ = rH θ := by
  simp [radialSmooth, integral_mul_const, hη.integral]

theorem radialSmooth_integrable (hη : RadialKernel η) (hr : Continuous rH) (κ ρ θ : ℝ) :
    Integrable (fun τ => η τ * rH (θ - κ * ρ * τ)) :=
  hη.integrable_mul (by fun_prop)

theorem le_radialSmooth (hη : RadialKernel η) (hr : Continuous rH) (hm : ∀ θ, m ≤ rH θ)
    (κ ρ θ : ℝ) : m ≤ radialSmooth η rH κ ρ θ := by
  calc
    m = ∫ τ, η τ * m := by rw [integral_mul_const, hη.integral, one_mul]
    _ ≤ _ := integral_mono (hη.integrable.mul_const m) (radialSmooth_integrable hη hr κ ρ θ)
      fun τ => mul_le_mul_of_nonneg_left (hm _) (hη.nonneg τ)

theorem radialSmooth_le (hη : RadialKernel η) (hr : Continuous rH) {M : ℝ}
    (hM : ∀ θ, rH θ ≤ M) (κ ρ θ : ℝ) : radialSmooth η rH κ ρ θ ≤ M := by
  calc
    _ ≤ ∫ τ, η τ * M := integral_mono (radialSmooth_integrable hη hr κ ρ θ)
      (hη.integrable.mul_const M) fun τ => mul_le_mul_of_nonneg_left (hM _) (hη.nonneg τ)
    _ = M := by rw [integral_mul_const, hη.integral, one_mul]

theorem radialSmooth_periodic {T : ℝ} (hp : Function.Periodic rH T) (κ ρ : ℝ) :
    Function.Periodic (radialSmooth η rH κ ρ) T := by
  intro θ
  unfold radialSmooth
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [show θ + T - κ * ρ * τ = θ - κ * ρ * τ + T by ring, hp]

/-- The common estimate for all changes of the parameters. -/
theorem abs_radialSmooth_sub_le (hη : RadialKernel η) (hL : LipschitzWith L rH)
    (κ ρ θ κ' ρ' θ' : ℝ) :
    |radialSmooth η rH κ ρ θ - radialSmooth η rH κ' ρ' θ'| ≤
      L * (|θ - θ'| + |κ * ρ - κ' * ρ'| * radialMoment η) := by
  unfold radialSmooth
  rw [← integral_sub (radialSmooth_integrable hη hL.continuous κ ρ θ)
    (radialSmooth_integrable hη hL.continuous κ' ρ' θ')]
  have hg : Integrable (fun τ => L * |θ - θ'| * η τ +
      L * |κ * ρ - κ' * ρ'| * (|τ| * η τ)) :=
    (hη.integrable.const_mul _).add (hη.integrable_moment.const_mul _)
  have hbound : ∀ τ, ‖η τ * rH (θ - κ * ρ * τ) - η τ * rH (θ' - κ' * ρ' * τ)‖ ≤
      L * |θ - θ'| * η τ + L * |κ * ρ - κ' * ρ'| * (|τ| * η τ) := by
    intro τ
    have h1 := hL.dist_le_mul (θ - κ * ρ * τ) (θ' - κ' * ρ' * τ)
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : |θ - κ * ρ * τ - (θ' - κ' * ρ' * τ)| ≤
        |θ - θ'| + |κ * ρ - κ' * ρ'| * |τ| := by
      rw [show θ - κ * ρ * τ - (θ' - κ' * ρ' * τ) =
        (θ - θ') - (κ * ρ - κ' * ρ') * τ by ring, ← abs_mul]
      exact abs_sub _ _
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη.nonneg τ)]
    calc
      _ ≤ η τ * (L * (|θ - θ'| + |κ * ρ - κ' * ρ'| * |τ|)) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)) (hη.nonneg τ)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall hbound)).trans_eq ?_
  rw [integral_add (hη.integrable.const_mul _) (hη.integrable_moment.const_mul _),
    integral_const_mul, integral_const_mul, hη.integral, ← radialMoment]
  ring

/-- A radial change costs `Cκ|ρ-ρ'|`, where `C = L ∫ |τ| η(τ) dτ` does not depend on `κ`. -/
theorem abs_radialSmooth_radial_sub_le (hη : RadialKernel η) (hL : LipschitzWith L rH)
    (hκ : 0 ≤ κ) (ρ ρ' θ : ℝ) :
    |radialSmooth η rH κ ρ θ - radialSmooth η rH κ ρ' θ| ≤
      L * radialMoment η * κ * |ρ - ρ'| := by
  refine (abs_radialSmooth_sub_le hη hL κ ρ θ κ ρ' θ).trans_eq ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg hκ, sub_self, abs_zero]
  ring

theorem lipschitzWith_radialSmooth (hη : RadialKernel η) (hL : LipschitzWith L rH) (κ : ℝ) :
    LipschitzWith (Real.toNNReal (L * (1 + |κ| * radialMoment η)))
      (fun x : ℝ × ℝ => radialSmooth η rH κ x.1 x.2) := by
  have hA := radialMoment_nonneg hη
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  refine (abs_radialSmooth_sub_le hη hL κ x.1 x.2 κ y.1 y.2).trans ?_
  have h1 : |x.1 - y.1| ≤ dist x y := le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := le_max_right _ _
  rw [← mul_sub, abs_mul, mul_assoc (L : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  calc
    _ ≤ dist x y + |κ| * dist x y * radialMoment η := by gcongr
    _ = _ := by ring

/-- For a positive scale `c` the substitution `s = cτ` gives a convolution with the
scaled kernel `c⁻¹ η(s/c)`. -/
theorem integral_scaled_eq_convolution (η rH : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    ∫ τ, η τ * rH (θ - c * τ) =
      convolution (fun s => c⁻¹ * η (c⁻¹ * s)) rH (ContinuousLinearMap.lsmul ℝ ℝ) volume θ := by
  have h := Measure.integral_comp_mul_left (fun s => η (c⁻¹ * s) * rH (θ - s)) c
  simp only [inv_mul_cancel_left₀ hc.ne', abs_of_pos (inv_pos.2 hc), smul_eq_mul] at h
  rw [h, ← integral_const_mul]
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_assoc]

/-- The average is smooth in both variables for `ρ > 0`. -/
theorem contDiffOn_radialSmooth (hη : RadialKernel η) (hr : Continuous rH) (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => radialSmooth η rH κ x.1 x.2) {x | 0 < x.1} := by
  intro x hx
  have hx1 : 0 < x.1 := hx
  obtain ⟨R, hR⟩ := hη.compact.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hzero : ∀ t, |R| < |t| → η t = 0 := by
    intro t ht
    by_contra hne
    have := hR (subset_tsupport η hne)
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    exact absurd (this.trans (le_abs_self R)) (not_le.2 ht)
  have hconv := contDiffOn_convolution_left_with_param (μ := (volume : Measure ℝ)) (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ) (f := rH)
    (g := fun ρ s : ℝ => (κ * ρ)⁻¹ * η ((κ * ρ)⁻¹ * s)) (s := Ioo 0 (2 * x.1))
    (k := closedBall 0 (κ * (2 * x.1) * |R|)) isOpen_Ioo (isCompact_closedBall _ _)
    (by
      intro ρ s hρ hs
      have hc : 0 < κ * ρ := mul_pos hκ hρ.1
      rw [mem_closedBall, Real.dist_eq, sub_zero, not_le] at hs
      rw [hzero _ ?_, mul_zero]
      rw [abs_mul, abs_of_pos (inv_pos.2 hc), lt_inv_mul_iff₀ hc]
      refine lt_of_le_of_lt ?_ hs
      have := hρ.2.le
      gcongr)
    hr.locallyIntegrable
    (by
      have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (κ * p.1)⁻¹)
          (Ioo 0 (2 * x.1) ×ˢ univ) :=
        ContDiffOn.inv (by fun_prop) fun p hp => (mul_pos hκ hp.1.1).ne'
      exact hinv.mul (hη.smooth.comp_contDiffOn (hinv.mul contDiffOn_snd)))
  have hU : Ioo 0 (2 * x.1) ×ˢ (univ : Set ℝ) ∈ 𝓝 x :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hx1, by linarith⟩, mem_univ _⟩
  refine ((hconv.contDiffAt hU).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU] with y hy
  exact integral_scaled_eq_convolution η rH (mul_pos hκ hy.1.1) y.2

theorem RadialCutoff.at_zero (hχ : RadialCutoff χ) : χ 0 = 1 := hχ.one.self_of_nhds

theorem RadialCutoff.nonneg (hχ : RadialCutoff χ) (ρ : ℝ) : 0 ≤ χ ρ := by
  rcases le_total ρ (1 / 2) with h | h
  · exact (hχ.zero _ le_rfl).ge.trans (hχ.antitone h)
  · exact (hχ.zero _ h).ge

theorem RadialCutoff.le_one (hχ : RadialCutoff χ) {ρ : ℝ} (hρ : 0 ≤ ρ) : χ ρ ≤ 1 :=
  (hχ.antitone hρ).trans_eq hχ.at_zero

/-- The cutoff is Lipschitz on the half-line that carries the radial variable. -/
theorem RadialCutoff.exists_lipschitzOnWith (hχ : RadialCutoff χ) :
    ∃ D : ℝ≥0, LipschitzOnWith D χ (Ici 0) := by
  have hc : Continuous (deriv χ) := hχ.smooth.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hd : Differentiable ℝ χ := hχ.smooth.differentiable (by simp)
  refine ⟨D.toNNReal, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖deriv χ t‖ ≤ D.toNNReal := by
    intro t ht
    rcases le_or_gt t 1 with h | h
    · exact (hD t ⟨ht, h⟩).trans (Real.le_coe_toNNReal D)
    · have he : χ =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h] with u hu
        exact hχ.zero u (by have := mem_Ioi.1 hu; linarith)
      rw [he.deriv_eq, deriv_const, norm_zero]
      exact NNReal.coe_nonneg _
  simpa only [dist_eq_norm] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le (fun t _ => hd t) hbound hb ha

theorem radialProfile_zero (hη : RadialKernel η) (hχ : RadialCutoff χ) (θ : ℝ) :
    radialProfile η rH χ m κ 0 θ = rH θ := by
  rw [radialProfile, hχ.at_zero, radialSmooth_zero hη]
  ring

theorem radialProfile_of_half_le (hχ : RadialCutoff χ) {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) (θ : ℝ) :
    radialProfile η rH χ m κ ρ θ = m := by
  rw [radialProfile, hχ.zero ρ hρ, zero_mul, add_zero]

theorem le_radialProfile (hη : RadialKernel η) (hχ : RadialCutoff χ) (hr : Continuous rH)
    (hm : ∀ θ, m ≤ rH θ) (κ ρ θ : ℝ) : m ≤ radialProfile η rH χ m κ ρ θ :=
  le_add_of_nonneg_right
    (mul_nonneg (hχ.nonneg ρ) (sub_nonneg.2 (le_radialSmooth hη hr hm κ ρ θ)))

theorem radialProfile_periodic {T : ℝ} (hp : Function.Periodic rH T) (κ ρ : ℝ) :
    Function.Periodic (radialProfile η rH χ m κ ρ) T := by
  intro θ
  rw [radialProfile, radialSmooth_periodic hp κ ρ θ, radialProfile]

theorem contDiffOn_radialProfile (hη : RadialKernel η) (hχ : RadialCutoff χ)
    (hr : Continuous rH) (hκ : 0 < κ) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => radialProfile η rH χ m κ x.1 x.2) {x | 0 < x.1} :=
  contDiffOn_const.add ((hχ.smooth.comp_contDiffOn contDiffOn_fst).mul
    ((contDiffOn_radialSmooth hη hr hκ).sub contDiffOn_const))

/-- The profile is jointly Lipschitz for `ρ ≥ 0`. -/
theorem exists_lipschitzOnWith_radialProfile (hη : RadialKernel η) (hχ : RadialCutoff χ)
    (hL : LipschitzWith L rH) (hm : ∀ θ, m ≤ rH θ) {T : ℝ} (hT : T ≠ 0)
    (hp : Function.Periodic rH T) (κ : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => radialProfile η rH χ m κ x.1 x.2)
      {x | 0 ≤ x.1} := by
  obtain ⟨D, hD⟩ := hχ.exists_lipschitzOnWith
  obtain ⟨M, hM⟩ := (hp.isBounded_of_continuous hT hL.continuous).bddAbove
  have hM' : ∀ θ, rH θ ≤ M := fun θ => hM (mem_range_self θ)
  have hmM : 0 ≤ M - m := sub_nonneg.2 ((hm 0).trans (hM' 0))
  have hS := lipschitzWith_radialSmooth hη hL κ
  set S : ℝ≥0 := Real.toNNReal (L * (1 + |κ| * radialMoment η))
  refine ⟨D * (M - m).toNNReal + S, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have h1 : |χ x.1 - χ y.1| ≤ D * dist x y := by
    have h := hD.dist_le_mul x.1 hx y.1 hy
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) D.coe_nonneg)
  have h2 := hS.dist_le_mul x y
  rw [Real.dist_eq] at h2
  have h3 : |radialSmooth η rH κ x.1 x.2 - m| ≤ M - m := by
    rw [abs_of_nonneg (sub_nonneg.2 (le_radialSmooth hη hL.continuous hm κ x.1 x.2))]
    exact sub_le_sub_right (radialSmooth_le hη hL.continuous hM' κ x.1 x.2) m
  have h4 : |χ y.1| ≤ 1 := by
    rw [abs_of_nonneg (hχ.nonneg _)]
    exact hχ.le_one hy
  rw [Real.dist_eq, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hmM]
  calc
    _ = |(χ x.1 - χ y.1) * (radialSmooth η rH κ x.1 x.2 - m) +
        χ y.1 * (radialSmooth η rH κ x.1 x.2 - radialSmooth η rH κ y.1 y.2)| := by
      unfold radialProfile
      congr 1
      ring
    _ ≤ |χ x.1 - χ y.1| * |radialSmooth η rH κ x.1 x.2 - m| +
        |χ y.1| * |radialSmooth η rH κ x.1 x.2 - radialSmooth η rH κ y.1 y.2| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ D * dist x y * (M - m) + 1 * (S * dist x y) := by gcongr
    _ = _ := by ring

theorem differentiableAt_radialSmooth (hη : RadialKernel η) (hr : Continuous rH) (hκ : 0 < κ)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    DifferentiableAt ℝ (fun t => radialSmooth η rH κ t θ) ρ := by
  have hopen : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have h := ((contDiffOn_radialSmooth hη hr hκ).contDiffAt
    (hopen.mem_nhds (show (ρ, θ) ∈ {x : ℝ × ℝ | 0 < x.1} from hρ))).differentiableAt (by simp)
  exact h.comp ρ (f := fun t : ℝ => (t, θ)) (by fun_prop)

/-- `|∂ρ r₁| ≤ Cκ` with `C = L ∫ |τ| η(τ) dτ`. -/
theorem abs_deriv_radialSmooth_le (hη : RadialKernel η) (hL : LipschitzWith L rH)
    (hκ : 0 ≤ κ) (ρ θ : ℝ) :
    |deriv (fun t => radialSmooth η rH κ t θ) ρ| ≤ L * radialMoment η * κ := by
  have hA := radialMoment_nonneg hη
  have hC : 0 ≤ L * radialMoment η * κ := by positivity
  have hlip : ∀ t, ‖radialSmooth η rH κ t θ - radialSmooth η rH κ ρ θ‖ ≤
      L * radialMoment η * κ * ‖t - ρ‖ :=
    fun t => abs_radialSmooth_radial_sub_le hη hL hκ t ρ θ
  exact norm_deriv_le_of_lip' (f := fun t => radialSmooth η rH κ t θ) hC
    (Eventually.of_forall hlip)

/-- The radial derivative estimate, under the explicit smallness condition `Cκ ≤ m/2`. -/
theorem deriv_radialProfile_le (hη : RadialKernel η) (hχ : RadialCutoff χ)
    (hL : LipschitzWith L rH) (hm : ∀ θ, m ≤ rH θ) (hκ : 0 < κ)
    (hsmall : L * radialMoment η * κ ≤ m / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    DifferentiableAt ℝ (fun t => (1 - t) * radialProfile η rH χ m κ t θ) ρ ∧
      deriv (fun t => (1 - t) * radialProfile η rH χ m κ t θ) ρ ≤ -(m / 2) := by
  have h1 := (differentiableAt_radialSmooth hη hL.continuous hκ hρ θ).hasDerivAt
  have h2 : HasDerivAt χ (deriv χ ρ) ρ :=
    (hχ.smooth.differentiable (by simp) ρ).hasDerivAt
  have h3 := ((hasDerivAt_id ρ).const_sub 1).mul ((h2.mul (h1.sub_const m)).const_add m)
  have h4 : HasDerivAt (fun t => (1 - t) * radialProfile η rH χ m κ t θ)
      (-1 * radialProfile η rH χ m κ ρ θ + (1 - ρ) *
        (deriv χ ρ * (radialSmooth η rH κ ρ θ - m) +
          χ ρ * deriv (fun t => radialSmooth η rH κ t θ) ρ)) ρ := h3
  refine ⟨h4.differentiableAt, ?_⟩
  rw [h4.deriv]
  have hA := radialMoment_nonneg hη
  have hC : 0 ≤ L * radialMoment η * κ := by positivity
  have h5 := le_radialProfile hη hχ hL.continuous hm κ ρ θ
  have h6 : deriv χ ρ * (radialSmooth η rH κ ρ θ - m) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hχ.antitone.deriv_nonpos
      (sub_nonneg.2 (le_radialSmooth hη hL.continuous hm κ ρ θ))
  have h7 : χ ρ * deriv (fun t => radialSmooth η rH κ t θ) ρ ≤ L * radialMoment η * κ :=
    calc
      _ ≤ χ ρ * (L * radialMoment η * κ) := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_deriv_radialSmooth_le hη hL hκ.le ρ θ)) (hχ.nonneg ρ)
      _ ≤ _ := mul_le_of_le_one_left hC (hχ.le_one hρ.le)
  have h8 : (1 - ρ) * (deriv χ ρ * (radialSmooth η rH κ ρ θ - m) +
      χ ρ * deriv (fun t => radialSmooth η rH κ t θ) ρ) ≤ L * radialMoment η * κ :=
    calc
      _ ≤ (1 - ρ) * (L * radialMoment η * κ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := mul_le_of_le_one_left hC (by linarith)
  linarith

/-- One threshold for `κ` works for all `0 < ρ < 1` and all angles. -/
theorem exists_kappa_radialProfile (hη : RadialKernel η) (hχ : RadialCutoff χ)
    (hL : LipschitzWith L rH) (hm0 : 0 < m) (hm : ∀ θ, m ≤ rH θ) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ ρ, 0 < ρ → ρ < 1 → ∀ θ,
      DifferentiableAt ℝ (fun t => (1 - t) * radialProfile η rH χ m κ t θ) ρ ∧
        deriv (fun t => (1 - t) * radialProfile η rH χ m κ t θ) ρ ≤ -(m / 2) := by
  have hC : 0 ≤ L * radialMoment η := mul_nonneg L.coe_nonneg (radialMoment_nonneg hη)
  refine ⟨m / (2 * (L * radialMoment η + 1)), by positivity, fun κ hκ hle ρ hρ hρ1 θ =>
    deriv_radialProfile_le hη hχ hL hm hκ ?_ hρ hρ1 θ⟩
  rw [le_div_iff₀ (by positivity)] at hle
  nlinarith

end Smooth

/-- The radial function of Proposition 4.1, Step 2, with all its stated analytic properties.
The only hypotheses are those on the boundary function of the hexagon. -/
theorem exists_radialProfile {rH : ℝ → ℝ} {L : ℝ≥0} {m : ℝ} (hL : LipschitzWith L rH)
    (hm0 : 0 < m) (hm : ∀ θ, m ≤ rH θ) (hp : Function.Periodic rH (Real.pi / 3)) :
    ∃ r : ℝ → ℝ → ℝ,
      (∀ θ, r 0 θ = rH θ) ∧ (∀ ρ θ, m ≤ r ρ θ) ∧ (∀ ρ, 1 / 2 ≤ ρ → ∀ θ, r ρ θ = m) ∧
      (∀ ρ, Function.Periodic (r ρ) (Real.pi / 3)) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} ∧
      ∀ ρ, 0 < ρ → ρ < 1 → ∀ θ, DifferentiableAt ℝ (fun t => (1 - t) * r t θ) ρ ∧
        deriv (fun t => (1 - t) * r t θ) ρ ≤ -(m / 2) := by
  obtain ⟨η, hη⟩ := radialKernel_exists
  obtain ⟨χ, hχ⟩ := radialCutoff_exists
  obtain ⟨κ, hκ, hbound⟩ := exists_kappa_radialProfile hη hχ hL hm0 hm
  exact ⟨radialProfile η rH χ m κ, radialProfile_zero hη hχ,
    le_radialProfile hη hχ hL.continuous hm κ, fun ρ hρ => radialProfile_of_half_le hχ hρ,
    radialProfile_periodic hp κ,
    exists_lipschitzOnWith_radialProfile hη hχ hL hm (by positivity) hp κ,
    contDiffOn_radialProfile hη hχ hL.continuous hκ, hbound κ hκ le_rfl⟩

end Elastic
