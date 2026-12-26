-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
/- The derivative in time of a ball average along the cone from a point. The average is written
as the integral of `u` against a smooth compactly supported kernel. The time derivative of the
kernel is minus a divergence, so the weak derivatives of `u` give the velocity integral. -/
public import Elastic.Definitions
public import Elastic.Cone

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic.Cone

open scoped ContDiff

/-- The inverse of `step x c r t` for nonzero `r` and `t`. -/
def chart (x c : V) (r t : ℝ) (w : V) : V := r⁻¹ • (t⁻¹ • (w - x) - (c - x))

/-- For positive r and t, the averaging density transported to the target ball. -/
def kernel (φ : V → ℝ) (x c : V) (r t : ℝ) (w : V) : ℝ :=
  ((t * r) ^ 3)⁻¹ * φ (chart x c r t w)

/-- Formula for the time derivative of `kernel` for smooth φ and nonzero r and t. -/
def kernelDot (φ : V → ℝ) (x c : V) (r t : ℝ) (w : V) : ℝ :=
  -(3 / t) * kernel φ x c r t w +
    ((t * r) ^ 3)⁻¹ * fderiv ℝ φ (chart x c r t w) (-(r⁻¹ * (t ^ 2)⁻¹) • (w - x))

/-- The kernel times a component of the velocity of the cone. -/
def flux (φ : V → ℝ) (x c : V) (r t : ℝ) (j : Fin 3) (w : V) : ℝ :=
  kernel φ x c r t w * (t⁻¹ * (w - x) j)

variable {φ u : V → ℝ} {x c : V} {r t : ℝ}

theorem velocity_step (ht : t ≠ 0) (v : V) :
    t⁻¹ • (step x c r t v - x) = (c - x) + r • v := by
  rw [step, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem chart_step (hr : r ≠ 0) (ht : t ≠ 0) (v : V) :
    chart x c r t (step x c r t v) = v := by
  rw [chart, velocity_step ht, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem step_chart (hr : r ≠ 0) (ht : t ≠ 0) (w : V) :
    step x c r t (chart x c r t w) = w := by
  rw [step, chart, smul_smul r, mul_inv_cancel₀ hr, one_smul, add_sub_cancel, smul_smul,
    mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

/-- Change of variables for the affine map `step x c r t`. -/
theorem integral_step (hr : 0 < r) (ht : 0 < t) (F : V → ℝ) :
    ∫ v, F (step x c r t v) = ((t * r) ^ 3)⁻¹ * ∫ w, F w := by
  have h : ∀ v, step x c r t v = (x + t • (c - x)) + (t * r) • v := by
    intro v
    simp only [step, smul_add, smul_smul, add_assoc]
  simp_rw [h]
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
    (fun w => F ((x + t • (c - x)) + w)) (t * r) (hR := by positivity)
  rw [h1, integral_add_left_eq_self F (x + t • (c - x)), finrank_euclideanSpace_fin, smul_eq_mul]

theorem avg_eq_kernel (hr : 0 < r) (ht : 0 < t) :
    avg φ u x c r t = ∫ w, kernel φ x c r t w * u w := by
  have h := integral_step (x := x) (c := c) hr ht (fun w => φ (chart x c r t w) * u w)
  simp only [chart_step hr.ne' ht.ne'] at h
  rw [avg, h, ← integral_const_mul]
  simp only [kernel, mul_assoc]

/-- The support of the kernel stays in a fixed ball up to time `T`. -/
theorem chart_notMem (hφ : test (ball 0 1) φ) (hr : 0 < r) (ht : 0 < t) {T : ℝ} (hT : t ≤ T)
    {w : V} (hw : w ∉ closedBall x (T * (‖c - x‖ + r))) : chart x c r t w ∉ tsupport φ := by
  intro h
  apply hw
  have h1 : ‖chart x c r t w‖ < 1 := by simpa using hφ.2.2 h
  have h2 : w - x = t • ((c - x) + r • chart x c r t w) := by
    conv_lhs => rw [← step_chart (x := x) (c := c) hr.ne' ht.ne' w]
    rw [step, add_sub_cancel_left]
  rw [mem_closedBall, dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg ht.le]
  have h3 : ‖(c - x) + r • chart x c r t w‖ ≤ ‖c - x‖ + r := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  exact mul_le_mul hT h3 (norm_nonneg _) (ht.le.trans hT)

theorem kernel_eq_zero {w : V} (h : chart x c r t w ∉ tsupport φ) : kernel φ x c r t w = 0 := by
  rw [kernel, image_eq_zero_of_notMem_tsupport h, mul_zero]

theorem kernelDot_eq_zero {w : V} (h : chart x c r t w ∉ tsupport φ) :
    kernelDot φ x c r t w = 0 := by
  have h1 : fderiv ℝ φ (chart x c r t w) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h2 => h (tsupport_fderiv_subset ℝ h2)
  rw [kernelDot, kernel_eq_zero h, h1]
  simp

theorem kernel_hasDerivAt (hφ : ContDiff ℝ ∞ φ) (hr : r ≠ 0) (ht : t ≠ 0) (w : V) :
    HasDerivAt (fun s => kernel φ x c r s w) (kernelDot φ x c r t w) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s * r) ^ 3)⁻¹) (-(3 / t) * ((t * r) ^ 3)⁻¹) t := by
    have h := (((hasDerivAt_id t).mul_const r).pow 3).inv
      (pow_ne_zero 3 (mul_ne_zero ht hr))
    refine h.congr_deriv ?_
    simp only [id, Pi.pow_apply]
    push_cast
    field_simp
  have h2 : HasDerivAt (fun s : ℝ => chart x c r s w) (-(r⁻¹ * (t ^ 2)⁻¹) • (w - x)) t := by
    have h := (((hasDerivAt_inv ht).smul_const (w - x)).sub_const (c - x)).const_smul r⁻¹
    refine h.congr_deriv ?_
    rw [smul_smul, mul_neg]
  have h3 := ((hφ.differentiable (by simp)) (chart x c r t w)).hasFDerivAt.comp_hasDerivAt t h2
  refine (h1.mul h3).congr_deriv ?_
  simp only [kernelDot, kernel, Function.comp]
  ring

theorem chart_contDiff : ContDiff ℝ ∞ (chart x c r t) := by
  unfold chart
  fun_prop

theorem flux_test (hφ : test (ball 0 1) φ) (hr : 0 < r) (ht : 0 < t) (j : Fin 3) :
    test univ (flux φ x c r t j) := by
  refine ⟨?_, ?_, subset_univ _⟩
  · have h1 : ContDiff ℝ ∞ fun w : V => (w - x) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_id.sub contDiff_const)
    exact (contDiff_const.mul (hφ.1.comp chart_contDiff)).mul (contDiff_const.mul h1)
  · refine HasCompactSupport.intro (isCompact_closedBall x (t * (‖c - x‖ + r))) fun w hw => ?_
    rw [flux, kernel_eq_zero (chart_notMem hφ hr ht le_rfl hw), zero_mul]

theorem sum_basisVec (y : V) : ∑ j, y j • (basisVec j : V) = y := by
  ext i
  fin_cases i <;> simp [basisVec, Fin.sum_univ_three]

theorem flux_fderiv (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) (w : V) :
    fderiv ℝ (flux φ x c r t j) w (basisVec j) = t⁻¹ * kernel φ x c r t w +
      ((t * r) ^ 3)⁻¹ * (r⁻¹ * (t ^ 2)⁻¹) *
        ((w - x) j * fderiv ℝ φ (chart x c r t w) (basisVec j)) := by
  have h1 : HasFDerivAt (chart x c r t) (r⁻¹ • t⁻¹ • ContinuousLinearMap.id ℝ V) w :=
    ((((hasFDerivAt_id w).sub_const x).const_smul t⁻¹).sub_const (c - x)).const_smul r⁻¹
  have h2 := (((hφ.differentiable (by simp)) (chart x c r t w)).hasFDerivAt.comp w h1).const_mul
    ((t * r) ^ 3)⁻¹
  have h3 : HasFDerivAt (fun w : V => t⁻¹ * (w - x) j)
      (t⁻¹ • (EuclideanSpace.proj j : V →L[ℝ] ℝ)) w :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const x)).const_mul t⁻¹
  have h4 : HasFDerivAt (flux φ x c r t j) _ w := h2.mul h3
  rw [h4.fderiv]
  simp [basisVec, kernel]
  ring

/-- The expression `kernelDot` equals minus the divergence of the flux. -/
theorem kernelDot_eq (hφ : ContDiff ℝ ∞ φ) (w : V) :
    kernelDot φ x c r t w = -∑ j, fderiv ℝ (flux φ x c r t j) w (basisVec j) := by
  have h : fderiv ℝ φ (chart x c r t w) (w - x) =
      ∑ j, (w - x) j * fderiv ℝ φ (chart x c r t w) (basisVec j) := by
    conv_lhs => rw [← sum_basisVec (w - x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp only [flux_fderiv hφ, Finset.sum_add_distrib, ← Finset.mul_sum, ← h, kernelDot,
    map_smul, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem kernelDot_continuousOn (hφ : ContDiff ℝ ∞ φ) (hr : 0 < r) :
    ContinuousOn (fun z : ℝ × V => kernelDot φ x c r z.1 z.2) (Ioi 0 ×ˢ univ) := by
  have h0 : ∀ z ∈ (Ioi 0 ×ˢ univ : Set (ℝ × V)), z.1 ≠ 0 := fun z hz => (mem_Ioi.mp hz.1).ne'
  have h1 : ContinuousOn (fun z : ℝ × V => chart x c r z.1 z.2) (Ioi 0 ×ˢ univ) :=
    (((continuousOn_fst.inv₀ h0).smul (continuousOn_snd.sub continuousOn_const)).sub
      continuousOn_const).const_smul r⁻¹
  have h2 : ContinuousOn (fun z : ℝ × V => ((z.1 * r) ^ 3)⁻¹) (Ioi 0 ×ˢ univ) :=
    ((continuousOn_fst.mul continuousOn_const).pow 3).inv₀
      fun z hz => pow_ne_zero 3 (mul_ne_zero (h0 z hz) hr.ne')
  have h3 : ContinuousOn (fun z : ℝ × V => -(r⁻¹ * (z.1 ^ 2)⁻¹) • (z.2 - x)) (Ioi 0 ×ˢ univ) :=
    ((continuousOn_const.mul ((continuousOn_fst.pow 2).inv₀
      fun z hz => pow_ne_zero 2 (h0 z hz))).neg).smul (continuousOn_snd.sub continuousOn_const)
  exact ((continuousOn_const.div continuousOn_fst h0).neg.mul
    (h2.mul (hφ.continuous.comp_continuousOn h1))).add
    (h2.mul (((hφ.continuous_fderiv (by simp)).comp_continuousOn h1).clm_apply h3))

/-- Differentiation under the integral for the kernel form of the average. -/
theorem avg_hasDerivAt_kernelDot (hφ : test (ball 0 1) φ) (hu : Continuous u)
    (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (avg φ u x c r) (∫ w, kernelDot φ x c r t w * u w) t := by
  let R : ℝ := 2 * t * (‖c - x‖ + r)
  have hsub : Icc (t / 2) (2 * t) ×ˢ closedBall x R ⊆ (Ioi 0 ×ˢ univ : Set (ℝ × V)) :=
    fun z hz => ⟨(half_pos ht).trans_le hz.1.1, mem_univ _⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall x R)).exists_bound_of_continuousOn
    (((kernelDot_continuousOn (x := x) (c := c) hφ.1 hr).mono hsub).mul
      (hu.comp continuous_snd).continuousOn)
  have hker : ∀ s, Continuous fun w => kernel φ x c r s w * u w := fun s =>
    (continuous_const.mul (hφ.1.continuous.comp chart_contDiff.continuous)).mul hu
  have hdot : Continuous fun w => kernelDot φ x c r t w * u w := by
    refine Continuous.mul ?_ hu
    exact (kernelDot_continuousOn (x := x) (c := c) hφ.1 hr).comp_continuous
      (Continuous.prodMk_right t) fun w => ⟨ht, mem_univ _⟩
  have hint : Integrable (fun w => kernel φ x c r t w * u w) := by
    refine (hker t).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall x (t * (‖c - x‖ + r))) fun w hw => ?_)
    rw [kernel_eq_zero (chart_notMem hφ hr ht le_rfl hw), zero_mul]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V))
    (F := fun s w => kernel φ x c r s w * u w) (F' := fun s w => kernelDot φ x c r s w * u w)
    (bound := (closedBall x R).indicator fun _ => M)
    (Icc_mem_nhds (half_lt_self ht) (by linarith : t < 2 * t))
    (Eventually.of_forall fun s => (hker s).aestronglyMeasurable) hint
    hdot.aestronglyMeasurable
    (Eventually.of_forall fun w s hs => by
      by_cases hw : w ∈ closedBall x R
      · rw [indicator_of_mem hw]
        exact hM (s, w) ⟨hs, hw⟩
      · rw [indicator_of_notMem hw, kernelDot_eq_zero
          (chart_notMem hφ hr ((half_pos ht).trans_le hs.1) hs.2 hw), zero_mul, norm_zero])
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne))
    (Eventually.of_forall fun w s hs =>
      (kernel_hasDerivAt hφ.1 hr.ne' ((half_pos ht).trans_le hs.1).ne' w).mul_const (u w))
  refine key.2.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact avg_eq_kernel hr hs

/-- The velocity integral in the coordinates of the target ball. -/
theorem velocity_eq_flux {g : V → Fin 3 → ℝ} (hr : 0 < r) (ht : 0 < t) :
    velocity φ g x c r t = ∫ w, ∑ j, g w j * flux φ x c r t j w := by
  have h := integral_step (x := x) (c := c) hr ht
    (fun w => φ (chart x c r t w) * ∑ j, g w j * (t⁻¹ • (w - x)) j)
  simp only [chart_step hr.ne' ht.ne', velocity_step ht.ne'] at h
  rw [velocity, h, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [flux, kernel, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The weak derivatives turn the time derivative of the kernel into the velocity integral. -/
theorem integral_kernelDot {g : V → Fin 3 → ℝ} (hφ : test (ball 0 1) φ) (hu : Continuous u)
    (hg : ∀ j, LocallyIntegrable (fun v => g v j) volume)
    (hweak : ∀ j, weakPartial univ u (fun v => g v j) j) (hr : 0 < r) (ht : 0 < t) :
    ∫ w, kernelDot φ x c r t w * u w = velocity φ g x c r t := by
  have hf := fun j => flux_test (x := x) (c := c) hφ hr ht j
  have h1 : ∀ j, Integrable fun w => u w * fderiv ℝ (flux φ x c r t j) w (basisVec j) := fun j =>
    (hu.mul (((hf j).1.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      (((hf j).2.1.fderiv_apply ℝ (basisVec j)).mul_left)
  have h2 : ∀ j, Integrable fun w => g w j * flux φ x c r t j w := fun j =>
    (hg j).integrable_smul_right_of_hasCompactSupport (hf j).1.continuous (hf j).2.1
  have h3 : ∀ j, (∫ w, u w * fderiv ℝ (flux φ x c r t j) w (basisVec j)) =
      -∫ w, g w j * flux φ x c r t j w := fun j => by
    simpa only [Measure.restrict_univ] using hweak j _ (hf j)
  rw [velocity_eq_flux hr ht, integral_finsetSum _ fun j _ => h2 j]
  have h4 : ∀ w, kernelDot φ x c r t w * u w =
      -∑ j, u w * fderiv ℝ (flux φ x c r t j) w (basisVec j) := fun w => by
    rw [kernelDot_eq hφ.1, ← Finset.mul_sum]
    ring
  simp_rw [h4]
  rw [integral_neg, integral_finsetSum _ fun j _ => h1 j]
  simp_rw [h3]
  rw [Finset.sum_neg_distrib, neg_neg]

/-- The time derivative of the average of a continuous function with locally integrable weak
derivatives, along the cone from `x` to the ball of centre `c` and radius `r`. -/
theorem avg_hasDerivAt {φ u : V → ℝ} {g : V → Fin 3 → ℝ}
    (hφ : test (ball 0 1) φ) (hu : Continuous u)
    (hg : ∀ j, LocallyIntegrable (fun v => g v j) volume)
    (hweak : ∀ j, weakPartial univ u (fun v => g v j) j)
    (x c : V) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (avg φ u x c r) (velocity φ g x c r t) t :=
  integral_kernelDot (x := x) (c := c) hφ hu hg hweak hr ht ▸
    avg_hasDerivAt_kernelDot hφ hu hr ht

end Elastic.Cone
