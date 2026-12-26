-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Slices

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

open scoped ContDiff Convolution

variable {n m : ℕ}

theorem weakGradient_iff {U : Set (Space n)} {y : Field n} :
    weakGradient U y ↔
      ∀ i j, weakPartial U (fun x => y.val x i) (fun x => y.grad x i j) j :=
  ⟨fun h i j φ hφ => h φ hφ i j, fun h φ hφ i j => h i j φ hφ⟩

/-! ### Mollification -/

/-- Convolution with a normalized smooth bump function. -/
def mollify (ρ : ContDiffBump (0 : Space n)) (f : Space n → ℝ) : Space n → ℝ :=
  ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

/-- Bump functions supported in the ball of radius `1 / (k + 1)`. -/
def bump (n k : ℕ) : ContDiffBump (0 : Space n) where
  rIn := 1 / ((k : ℝ) + 1) / 2
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem bump_rOut (n : ℕ) : Tendsto (fun k => (bump n k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem mollify_integrable (ρ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : Integrable f) : Integrable (mollify ρ f) :=
  ρ.integrable_normed.integrable_convolution _ hf

theorem mollify_contDiff (ρ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : Integrable f) : ContDiff ℝ ∞ (mollify ρ f) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed hf.locallyIntegrable

theorem mollify_integral (ρ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : Integrable f) : (∫ x, mollify ρ f x) = ∫ x, f x := by
  unfold mollify
  rw [integral_convolution _ ρ.integrable_normed hf, ρ.integral_normed]
  simp

theorem mollify_nonneg (ρ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : ∀ x, 0 ≤ f x) (x : Space n) : 0 ≤ mollify ρ f x :=
  integral_nonneg fun t => mul_nonneg (ρ.nonneg_normed t) (hf _)

theorem mollify_add (ρ : ContDiffBump (0 : Space n)) {f g : Space n → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    mollify ρ (f + g) = mollify ρ f + mollify ρ g :=
  ConvolutionExists.distrib_add
    (ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed hf.locallyIntegrable)
    (ρ.hasCompactSupport_normed.convolutionExists_left _ ρ.continuous_normed hg.locallyIntegrable)

theorem mollify_ae {f : Space n → ℝ} (hf : Integrable f) :
    ∀ᵐ x, Tendsto (fun k => mollify (bump n k) f x) atTop (𝓝 (f x)) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) (bump_rOut n)
    (Eventually.of_forall fun k => by simp only [bump]; linarith) hf.locallyIntegrable

/-- For nonnegative functions the convergence in `L¹` follows from the convergence almost
everywhere and the equality of the integrals. -/
theorem mollify_L1_nonneg {f : Space n → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun k => ∫ x, |mollify (bump n k) f x - f x|) atTop (𝓝 0) := by
  have hi : ∀ k, Integrable fun x => max (f x - mollify (bump n k) f x) 0 := fun k =>
    (hf.sub (mollify_integrable _ hf)).pos_part
  have h1 : Tendsto (fun k => ∫ x, max (f x - mollify (bump n k) f x) 0) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume)
      (F := fun k x => max (f x - mollify (bump n k) f x) 0) (f := fun _ => (0 : ℝ)) f
      (fun k => (hi k).aestronglyMeasurable) hf
      (fun k => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (mollify_nonneg _ h0 x)) (h0 x))
      (by
        filter_upwards [mollify_ae hf] with x hx
        have h := ((tendsto_const_nhds (x := f x)).sub hx).max (tendsto_const_nhds (x := (0 : ℝ)))
        rwa [sub_self, max_self] at h)
    simpa using h
  have h2 : ∀ k, (∫ x, |mollify (bump n k) f x - f x|) =
      2 * ∫ x, max (f x - mollify (bump n k) f x) 0 := by
    intro k
    have hp : ∀ x, |mollify (bump n k) f x - f x| =
        (mollify (bump n k) f x - f x) + 2 * max (f x - mollify (bump n k) f x) 0 := by
      intro x
      rcases le_total (f x) (mollify (bump n k) f x) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    simp_rw [hp]
    have hd : Integrable fun x => mollify (bump n k) f x - f x := (mollify_integrable _ hf).sub hf
    rw [integral_add hd ((hi k).const_mul 2), integral_sub (mollify_integrable _ hf) hf, mollify_integral _ hf, sub_self, zero_add,
      integral_const_mul]
  simp_rw [h2]
  simpa using h1.const_mul 2

theorem mollify_L1 {f : Space n → ℝ} (hf : Integrable f) :
    Tendsto (fun k => ∫ x, |mollify (bump n k) f x - f x|) atTop (𝓝 0) := by
  let P : Space n → ℝ := fun x => max (f x) 0
  let N : Space n → ℝ := fun x => max (-f x) 0
  have hP : Integrable P := hf.pos_part
  have hN : Integrable N := hf.neg_part
  have hsum : f + N = P := by
    funext x
    change f x + max (-f x) 0 = max (f x) 0
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hlim := (mollify_L1_nonneg hP fun _ => le_max_right _ _).add
    (mollify_L1_nonneg hN fun _ => le_max_right _ _)
  rw [add_zero] at hlim
  have habs : ∀ {g : Space n → ℝ}, Integrable g → ∀ k,
      Integrable fun x => |mollify (bump n k) g x - g x| :=
    fun hg k => ((mollify_integrable _ hg).sub hg).abs
  refine squeeze_zero (fun k => integral_nonneg fun _ => abs_nonneg _) (fun k => ?_) hlim
  rw [← integral_add (habs hP k) (habs hN k)]
  refine integral_mono (habs hf k) ((habs hP k).add (habs hN k)) fun x => ?_
  have h1 := congrFun (mollify_add (bump n k) hf hN) x
  rw [hsum, Pi.add_apply] at h1
  have h2 := congrFun hsum x
  rw [Pi.add_apply] at h2
  have h3 : mollify (bump n k) f x - f x =
      (mollify (bump n k) P x - P x) - (mollify (bump n k) N x - N x) := by
    rw [h1, ← h2]; ring
  change |mollify (bump n k) f x - f x| ≤ _
  rw [h3]
  exact abs_sub _ _

/-- At a point whose ball lies in `S`, the classical derivative of the mollified function is
the mollified weak derivative. -/
theorem fderiv_mollify {U S : Set (Space n)} (hU : MeasurableSet U)
    (hSU : S ⊆ U) {u g : Space n → ℝ} {j : Fin n} (h : weakPartial U u g j)
    (hu : Integrable (S.indicator u)) (ρ : ContDiffBump (0 : Space n)) {x : Space n}
    (hx : closedBall x ρ.rOut ⊆ S) :
    fderiv ℝ (mollify ρ (S.indicator u)) x (basisVec j) = mollify ρ (S.indicator g) x := by
  let η : Space n → ℝ := ρ.normed volume
  have hη : ContDiff ℝ ∞ η := ρ.contDiff_normed
  have hηc : HasCompactSupport η := ρ.hasCompactSupport_normed
  let φ : Space n → ℝ := fun t => η (x - t)
  have hφs : ∀ t, t ∉ closedBall x ρ.rOut → φ t = 0 := by
    intro t ht
    refine Function.notMem_support.mp fun hh => ht ?_
    have := hh
    change x - t ∈ Function.support (ρ.normed volume) at this
    rw [ρ.support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm, dist_comm] at this
    exact this.le
  have hts : tsupport φ ⊆ closedBall x ρ.rOut :=
    closure_minimal (fun t ht => by_contra fun hh => ht (hφs t hh)) isClosed_closedBall
  have hφ : test U φ := ⟨hη.comp (contDiff_const.sub contDiff_id),
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ρ.rOut)
      ((subset_tsupport φ).trans hts), hts.trans (hx.trans hSU)⟩
  have hdφ : ∀ t, fderiv ℝ φ t (basisVec j) = -fderiv ℝ η (x - t) (basisVec j) := by
    intro t
    have h1 := ((hη.differentiable (by simp)) (x - t)).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).sub (hasFDerivAt_id t))
    change fderiv ℝ (η ∘ fun t => x - t) t (basisVec j) = _
    have h2 : HasFDerivAt (η ∘ fun t => x - t) _ t := h1
    rw [h2.fderiv]
    simp
  have hdz : ∀ t, t ∉ S → fderiv ℝ φ t (basisVec j) = 0 := by
    intro t ht
    have := (tsupport_fderiv_subset ℝ (f := φ)).trans (hts.trans hx)
    rw [image_eq_zero_of_notMem_tsupport fun hh => ht (this hh)]
    rfl
  have hconv := (hηc.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hη.of_le (by simp)) hu.locallyIntegrable x (μ := volume)).fderiv
  have hexist := (hηc.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (Space n))
    (hη.continuous_fderiv (by simp)) hu.locallyIntegrable x (μ := volume)
  have h1 : fderiv ℝ (mollify ρ (S.indicator u)) x (basisVec j) =
      ∫ t, fderiv ℝ η (x - t) (basisVec j) * S.indicator u t := by
    change fderiv ℝ (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] S.indicator u) x (basisVec j) = _
    rw [hconv, convolution_def, ContinuousLinearMap.integral_apply hexist,
      ← integral_sub_left_eq_self (fun t => fderiv ℝ η (x - t) (basisVec j) * S.indicator u t)
        volume x]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [ContinuousLinearMap.precompL_apply]
  have h2 : mollify ρ (S.indicator g) x = ∫ t, η (x - t) * S.indicator g t := by
    change (η ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] S.indicator g) x = _
    rw [convolution_lsmul_swap]
    rfl
  have h3 := h φ hφ
  rw [← integral_indicator hU, ← integral_indicator hU] at h3
  have h4 : (∫ t, U.indicator (fun t => u t * fderiv ℝ φ t (basisVec j)) t) =
      -∫ t, fderiv ℝ η (x - t) (basisVec j) * S.indicator u t := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem (hSU ht), indicator_of_mem ht, hdφ]; ring
    · have h0 : fderiv ℝ φ t (basisVec j) = 0 := hdz t ht
      by_cases ht' : t ∈ U <;> simp [ht, ht', h0]
  have h5 : (∫ t, U.indicator (fun t => g t * φ t) t) = ∫ t, η (x - t) * S.indicator g t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem (hSU ht), indicator_of_mem ht, φ]; ring
    · have h0 : φ t = 0 := hφs t fun hh => ht (hx hh)
      by_cases ht' : t ∈ U <;> simp [ht, ht', h0]
  rw [h1, h2, ← h5]
  rw [h4] at h3
  exact neg_injective h3

/-! ### The chain rule for smooth outer functions -/

theorem tendsto_integral_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → X → ℝ} {a₀ : X → ℝ} {b : ℕ → X → ℝ} {b₀ : X → ℝ} {C : ℝ}
    (ha : ∀ k, AEStronglyMeasurable (a k) μ) (hC : ∀ k x, |a k x| ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => a k x) atTop (𝓝 (a₀ x)))
    (hb : ∀ k, Integrable (b k) μ) (hb₀ : Integrable b₀ μ)
    (h1 : Tendsto (fun k => ∫ x, |b k x - b₀ x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, a k x * b k x ∂μ) atTop (𝓝 (∫ x, a₀ x * b₀ x ∂μ)) := by
  have hbd : ∀ {f : X → ℝ}, Integrable f μ → ∀ k, Integrable (fun x => a k x * f x) μ :=
    fun hf k => hf.bdd_mul (ha k) (Eventually.of_forall (hC k))
  have hA : Tendsto (fun k => ∫ x, a k x * b₀ x ∂μ) atTop (𝓝 (∫ x, a₀ x * b₀ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * |b₀ x|)
      (fun k => (hbd hb₀ k).aestronglyMeasurable) (hb₀.abs.const_mul C) ?_ ?_
    · refine fun k => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC k x) (abs_nonneg _)
    · filter_upwards [hlim] with x hx using hx.mul_const _
  have hB : Tendsto (fun k => ∫ x, a k x * (b k x - b₀ x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (by simpa using h1.const_mul C)
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hbd ((hb k).sub hb₀) k).norm (((hb k).sub hb₀).abs.const_mul C)
      fun x => ?_
    change ‖a k x * (b k x - b₀ x)‖ ≤ C * |b k x - b₀ x|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC k x) (abs_nonneg _)
  have h := hB.add hA
  rw [zero_add] at h
  refine h.congr fun k => ?_
  have hs : Integrable (fun x => a k x * (b k x - b₀ x)) μ := hbd ((hb k).sub hb₀) k
  rw [← integral_add hs (hbd hb₀ k)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change a k x * (b k x - b₀ x) + a k x * b₀ x = a k x * b k x
  ring

theorem norm_le_sum (v : Space m) : ‖v‖ ≤ ∑ i, |v i| := by
  have h : v = ∑ i, v i • basisVec i := by
    ext k
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  calc ‖v‖ = ‖∑ i, v i • basisVec i‖ := by rw [← h]
    _ ≤ ∑ i, ‖v i • basisVec i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_smul, basisVec]

theorem clm_expand (T : Space m →L[ℝ] ℝ) (v : Space m) : T v = ∑ i, T (basisVec i) * v i := by
  have h : v = ∑ i, v i • basisVec i := by
    ext k
    simp [basisVec, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [mul_comm]

/-- The Sobolev chain rule for a continuously differentiable outer function with bounded
derivative. It is proved by mollification. -/
theorem weakPartial_comp {U : Set (Space n)} (hU : IsOpen U) {v : Space n → Space m}
    {G : Fin m → Space n → ℝ} {j : Fin n}
    (hv : ∀ i, LocallyIntegrableOn (fun x => v x i) U)
    (hG : ∀ i, LocallyIntegrableOn (G i) U)
    (hw : ∀ i, weakPartial U (fun x => v x i) (G i) j)
    {F : Space m → ℝ} (hF : ContDiff ℝ 1 F) {L : ℝ} (hL : ∀ w, ‖fderiv ℝ F w‖ ≤ L) :
    weakPartial U (fun x => F (v x))
      (fun x => ∑ i, fderiv ℝ F (v x) (basisVec i) * G i x) j := by
  intro φ hφ
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hK : IsCompact (tsupport φ) := hφ.2.1
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hφ.2.2
  let S := cthickening δ (tsupport φ)
  have hSc : IsCompact S := hK.cthickening
  have hKS : tsupport φ ⊆ S := self_subset_cthickening _
  let u : Fin m → Space n → ℝ := fun i => S.indicator fun x => v x i
  let g : Fin m → Space n → ℝ := fun i => S.indicator (G i)
  have hu : ∀ i, Integrable (u i) := fun i =>
    ((hv i).integrableOn_compact_subset hδU hSc).integrable_indicator hSc.measurableSet
  have hg : ∀ i, Integrable (g i) := fun i =>
    ((hG i).integrableOn_compact_subset hδU hSc).integrable_indicator hSc.measurableSet
  let V : Space n → Space m := fun x => WithLp.toLp 2 fun i => u i x
  let W : ℕ → Space n → Space m := fun k x => WithLp.toLp 2 fun i => mollify (bump n k) (u i) x
  have hW : ∀ k, ContDiff ℝ ∞ (W k) := fun k =>
    contDiff_euclidean.mpr fun i => mollify_contDiff _ (hu i)
  have hlip : LipschitzWith ⟨L, hL0⟩ F :=
    lipschitzWith_of_nnNorm_fderiv_le (hF.differentiable (by simp)) fun w => hL w
  have hdφ : Continuous fun x => fderiv ℝ φ x (basisVec j) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdφc : HasCompactSupport fun x => fderiv ℝ φ x (basisVec j) :=
    hφ.2.1.fderiv_apply ℝ _
  have hφc : Continuous φ := hφ.1.continuous
  obtain ⟨A, hA⟩ := hdφ.bounded_above_of_compact_support hdφc
  obtain ⟨B, hB⟩ := hφc.bounded_above_of_compact_support hφ.2.1
  have hVm : AEStronglyMeasurable V volume := by
    have h : AEMeasurable (fun x => fun i => u i x) volume :=
      AEMeasurable.of_eval fun i => (hu i).aestronglyMeasurable.aemeasurable
    exact ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).measurable.comp_aemeasurable
      h).aestronglyMeasurable
  have hWV : ∀ᵐ x, Tendsto (fun k => W k x) atTop (𝓝 (V x)) := by
    filter_upwards [ae_all_iff.mpr fun i => mollify_ae (hu i)] with x hx
    exact ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).tendsto _).comp (tendsto_pi_nhds.mpr hx)
  have hVv : ∀ x ∈ tsupport φ, V x = v x := by
    intro x hx
    ext i
    exact indicator_of_mem (hKS hx) (fun x => v x i)
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφ0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x (basisVec j) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)]
    rfl
  -- classical integration by parts for the smooth approximations
  have hibp : ∀ᶠ k in atTop, (∫ x, F (W k x) * fderiv ℝ φ x (basisVec j)) =
      -∑ i, ∫ x, (fderiv ℝ F (W k x) (basisVec i) * φ x) * mollify (bump n k) (g i) x := by
    filter_upwards [(bump_rOut n).eventually (ge_mem_nhds hδ)] with k hk
    have hC : ContDiff ℝ 1 fun x => F (W k x) := hF.comp ((hW k).of_le (by simp))
    have hd : ∀ x ∈ tsupport φ, fderiv ℝ (fun x => F (W k x)) x (basisVec j) =
        ∑ i, fderiv ℝ F (W k x) (basisVec i) * mollify (bump n k) (g i) x := by
      intro x hx
      have hWx := ((hW k).differentiable (by simp) x).hasFDerivAt
      have h1 : HasFDerivAt (fun x => F (W k x)) _ x :=
        ((hF.differentiable (by simp)) (W k x)).hasFDerivAt.comp x hWx
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, clm_expand]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 : HasFDerivAt (mollify (bump n k) (u i)) _ x :=
        (EuclideanSpace.proj i : Space m →L[ℝ] ℝ).hasFDerivAt.comp x hWx
      have hball : closedBall x (bump n k).rOut ⊆ S :=
        (closedBall_subset_closedBall hk).trans (closedBall_subset_cthickening hx δ)
      rw [← fderiv_mollify hU.measurableSet hδU (hw i) (hu i) (bump n k) hball, h2.fderiv]
      rfl
    have hint : ∀ {f : Space n → ℝ}, Continuous f → HasCompactSupport f → Integrable f :=
      fun h1 h2 => h1.integrable_of_hasCompactSupport h2
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun x => F (W k x)) (g := φ) (v := basisVec j)
      (hint (((hC.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφc)
        hφ.2.1.mul_left)
      (hint (hC.continuous.mul hdφ) hdφc.mul_left)
      (hint (hC.continuous.mul hφc) hφ.2.1.mul_left)
      (fun x _ => hC.differentiable (by simp) x)
      (fun x _ => hφ.1.differentiable (by simp) x)
    rw [h, ← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · simp only [hd x hx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [hφ0 x hx]
    · intro i _
      exact hint ((((hF.continuous_fderiv (by simp)).comp (hW k).continuous).clm_apply
        continuous_const).mul hφc |>.mul (mollify_contDiff _ (hg i)).continuous)
        (hφ.2.1.mul_left.mul_right)
  -- the limit of the left side
  have hlin : ∀ a b : Space m, |F a - F b| ≤ L * ∑ i, |a i - b i| := by
    intro a b
    have h := hlip.dist_le_mul a b
    rw [Real.dist_eq, dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_le_sum (a - b)) hL0)
  have hIV : Integrable fun x => F (V x) * fderiv ℝ φ x (basisVec j) := by
    have hbig : Integrable fun x =>
        |F 0| * |fderiv ℝ φ x (basisVec j)| + (L * ∑ i, |u i x|) * A :=
      ((hdφ.integrable_of_hasCompactSupport hdφc).abs.const_mul _).add
        (((integrable_finsetSum _ fun i _ => (hu i).abs).const_mul L).mul_const A)
    refine hbig.mono' ((hF.continuous.comp_aestronglyMeasurable hVm).mul
      hdφ.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    have h1 := hlin (V x) 0
    have h2 : |F (V x)| ≤ |F 0| + L * ∑ i, |u i x| := by
      have h3 : |F (V x)| ≤ |F 0| + |F (V x) - F 0| := by
        have := abs_add_le (F 0) (F (V x) - F 0)
        rwa [add_sub_cancel] at this
      refine h3.trans (add_le_add_right ?_ _)
      simpa [V] using h1
    have h4 : 0 ≤ L * ∑ i, |u i x| := by positivity
    have h5 : |fderiv ℝ φ x (basisVec j)| ≤ A := hA x
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (|F 0| + L * ∑ i, |u i x|) * |fderiv ℝ φ x (basisVec j)| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ _ := by
          rw [add_mul]
          exact add_le_add_right (mul_le_mul_of_nonneg_left h5 h4) _
  have hleft : Tendsto (fun k => ∫ x, F (W k x) * fderiv ℝ φ x (basisVec j)) atTop
      (𝓝 (∫ x, F (V x) * fderiv ℝ φ x (basisVec j))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun k => L * (∑ i, ∫ x, |mollify (bump n k) (u i) x - u i x|) * A)
        atTop (𝓝 0) := by
      have h := ((tendsto_finsetSum Finset.univ fun i _ => mollify_L1 (hu i)).const_mul
        L).mul_const A
      simpa using h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hz
    have hIW : Integrable fun x => F (W k x) * fderiv ℝ φ x (basisVec j) :=
      ((hF.continuous.comp (hW k).continuous).mul hdφ).integrable_of_hasCompactSupport
        hdφc.mul_left
    have hId : ∀ i, Integrable fun x => |mollify (bump n k) (u i) x - u i x| :=
      fun i => ((mollify_integrable _ (hu i)).sub (hu i)).abs
    rw [← integral_sub hIW hIV, ← integral_finsetSum _ fun i _ => hId i,
      ← integral_const_mul, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hIW.sub hIV).norm
      (((integrable_finsetSum _ fun i _ => hId i).const_mul L).mul_const A) fun x => ?_)
    change ‖F (W k x) * fderiv ℝ φ x (basisVec j) - F (V x) * fderiv ℝ φ x (basisVec j)‖ ≤ _
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hlin (W k x) (V x)) (hA x) (abs_nonneg _) (by positivity)
  -- the limit of the right side
  have hright : Tendsto (fun k => -∑ i, ∫ x,
        (fderiv ℝ F (W k x) (basisVec i) * φ x) * mollify (bump n k) (g i) x) atTop
      (𝓝 (-∑ i, ∫ x, (fderiv ℝ F (V x) (basisVec i) * φ x) * g i x)) := by
    refine (tendsto_finsetSum _ fun i _ => ?_).neg
    have hcF : Continuous fun w => fderiv ℝ F w (basisVec i) :=
      (hF.continuous_fderiv (by simp)).clm_apply continuous_const
    refine tendsto_integral_mul (C := L * B)
      (fun k => ((hcF.comp (hW k).continuous).mul hφc).aestronglyMeasurable) (fun k x => ?_) ?_
      (fun k => mollify_integrable _ (hg i)) (hg i) (mollify_L1 (hg i))
    · rw [abs_mul]
      have h1 : |fderiv ℝ F (W k x) (basisVec i)| ≤ L := by
        have := (fderiv ℝ F (W k x)).le_opNorm (basisVec i)
        rw [show ‖(basisVec i : Space m)‖ = 1 by simp [basisVec], mul_one] at this
        exact this.trans (hL _)
      exact mul_le_mul h1 (hB x) (abs_nonneg _) hL0
    · filter_upwards [hWV] with x hx
      exact ((hcF.tendsto (V x)).comp hx).mul_const _
  have hmain := tendsto_nhds_unique (hleft.congr' hibp) hright
  -- return to the domain
  have hl : (∫ x in U, F (v x) * fderiv ℝ φ x (basisVec j)) =
      ∫ x, F (V x) * fderiv ℝ φ x (basisVec j) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hdφ0 x fun hh => hx (hφ.2.2 hh), mul_zero]]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hVv x hx]
    · simp only [hdφ0 x hx, mul_zero]
  have hr : (∫ x in U, (∑ i, fderiv ℝ F (v x) (basisVec i) * G i x) * φ x) =
      ∑ i, ∫ x, (fderiv ℝ F (V x) (basisVec i) * φ x) * g i x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hφ0 x fun hh => hx (hφ.2.2 hh), mul_zero], ← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport φ
      · have hgx : ∀ i, g i x = G i x := fun i => indicator_of_mem (hKS hx) _
        simp only [hVv x hx, hgx, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      · simp [hφ0 x hx]
    · intro i _
      have hcF : Continuous fun w => fderiv ℝ F w (basisVec i) :=
        (hF.continuous_fderiv (by simp)).clm_apply continuous_const
      refine (hg i).bdd_mul (c := L * B)
        ((hcF.comp_aestronglyMeasurable hVm).mul hφc.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have h1 : ‖fderiv ℝ F (V x) (basisVec i)‖ ≤ L := by
        have := (fderiv ℝ F (V x)).le_opNorm (basisVec i)
        rw [show ‖(basisVec i : Space m)‖ = 1 by simp [basisVec], mul_one] at this
        exact this.trans (hL _)
      exact mul_le_mul h1 (hB x) (norm_nonneg _) hL0
  rw [hl, hr]
  exact hmain

/-- The chain rule passes to pointwise limits of outer functions whose derivatives are uniformly
bounded and converge at the values of the inner map. -/
theorem weakPartial_limit {U : Set (Space n)} (hU : IsOpen U) {v : Space n → Space m}
    {G : Fin m → Space n → ℝ} {j : Fin n}
    (hv : ∀ i, LocallyIntegrableOn (fun x => v x i) U)
    (hG : ∀ i, LocallyIntegrableOn (G i) U)
    (hw : ∀ i, weakPartial U (fun x => v x i) (G i) j)
    {F : ℕ → Space m → ℝ} (hF : ∀ k, ContDiff ℝ 1 (F k)) {L : ℝ}
    (hL : ∀ k w, ‖fderiv ℝ (F k) w‖ ≤ L) {F₀ : Space m → ℝ}
    (hlim : ∀ w, Tendsto (fun k => F k w) atTop (𝓝 (F₀ w)))
    {D : Fin m → Space n → ℝ} (hD : ∀ᵐ x ∂volume.restrict U, ∀ i,
      Tendsto (fun k => fderiv ℝ (F k) (v x) (basisVec i)) atTop (𝓝 (D i x))) :
    weakPartial U (fun x => F₀ (v x)) (fun x => ∑ i, D i x * G i x) j := by
  intro φ hφ
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0)
  have hdφ : Continuous fun x => fderiv ℝ φ x (basisVec j) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hvm : AEStronglyMeasurable v (volume.restrict U) := by
    have h : AEMeasurable (fun x => fun i => v x i) (volume.restrict U) :=
      AEMeasurable.of_eval fun i => (hv i).aestronglyMeasurable.aemeasurable
    exact ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).measurable.comp_aemeasurable
      h).aestronglyMeasurable
  -- a locally integrable function times a continuous one supported in `tsupport φ`
  have hprod : ∀ {f ψ : Space n → ℝ}, LocallyIntegrableOn f U → Continuous ψ →
      (∀ x, x ∉ tsupport φ → ψ x = 0) → IntegrableOn (fun x => f x * ψ x) U := by
    intro f ψ hf hψ h0
    have h1 := (hf.integrableOn_compact_subset hφ.2.2 hφ.2.1).mul_continuousOn
      hψ.continuousOn hφ.2.1
    refine ((integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp h1).integrableOn
    by_contra hh
    exact hx (by simp [h0 x hh])
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdφ0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x (basisVec j) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)]
    rfl
  obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ (hlim 0)).exists_norm_le
  have hbase : ∀ k, |F k 0| ≤ C := fun k => hC _ ⟨k, rfl⟩
  have hgrow : ∀ k w, |F k w| ≤ C + L * ∑ i, |w i| := by
    intro k w
    have hlip : LipschitzWith ⟨L, hL0⟩ (F k) :=
      lipschitzWith_of_nnNorm_fderiv_le ((hF k).differentiable (by simp)) fun w => hL k w
    have h := hlip.dist_le_mul w 0
    rw [Real.dist_eq, dist_zero_right] at h
    have h1 : |F k w| ≤ |F k 0| + |F k w - F k 0| := by
      have := abs_add_le (F k 0) (F k w - F k 0)
      rwa [add_sub_cancel] at this
    exact h1.trans (add_le_add (hbase k)
      (h.trans (mul_le_mul_of_nonneg_left (norm_le_sum w) hL0)))
  have hsum : ∀ {f : Fin m → Space n → ℝ}, (∀ i, LocallyIntegrableOn (f i) U) →
      LocallyIntegrableOn (fun x => ∑ i, |f i x|) U := by
    intro f hf
    have h := Finset.sum_induction (s := Finset.univ) (fun i x => |f i x|)
      (fun g => LocallyIntegrableOn g U) (fun _ _ => LocallyIntegrableOn.add)
      (locallyIntegrableOn_const 0) fun i _ => (hf i).norm
    convert h using 1
    funext x
    simp
  have hleft : Tendsto (fun k => ∫ x in U, F k (v x) * fderiv ℝ φ x (basisVec j)) atTop
      (𝓝 (∫ x in U, F₀ (v x) * fderiv ℝ φ x (basisVec j))) := by
    have hb : LocallyIntegrableOn (fun x => C + L * ∑ i, |v x i|) U :=
      (locallyIntegrableOn_const C).add ((hsum hv).smul L)
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      ((hF k).continuous.comp_aestronglyMeasurable hvm).mul hdφ.aestronglyMeasurable)
      (hprod hb hdφ hdφ0).norm ?_ (Eventually.of_forall fun x => (hlim (v x)).mul_const _)
    refine fun k => Eventually.of_forall fun x => ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hgrow k (v x)).trans (le_abs_self _)) (norm_nonneg _)
  have hright : Tendsto (fun k => ∫ x in U,
        (∑ i, fderiv ℝ (F k) (v x) (basisVec i) * G i x) * φ x) atTop
      (𝓝 (∫ x in U, (∑ i, D i x * G i x) * φ x)) := by
    have hb : LocallyIntegrableOn (fun x => L * ∑ i, |G i x|) U := (hsum hG).smul L
    refine tendsto_integral_of_dominated_convergence _ (fun k => ?_)
      (hprod hb hφ.1.continuous hφ0).norm ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ hφ.1.continuous.aestronglyMeasurable
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      exact ((((hF k).continuous_fderiv (by simp)).clm_apply
        continuous_const).comp_aestronglyMeasurable hvm).mul (hG i).aestronglyMeasurable
    · refine fun k => Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (norm_nonneg _)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      have h1 := (fderiv ℝ (F k) (v x)).le_opNorm (basisVec i)
      rw [show ‖(basisVec i : Space m)‖ = 1 by simp [basisVec], mul_one] at h1
      exact mul_le_mul_of_nonneg_right (h1.trans (hL k _)) (norm_nonneg _)
    · filter_upwards [hD] with x hx
      exact (tendsto_finsetSum _ fun i _ => (hx i).mul_const _).mul_const _
  have hk := fun k => weakPartial_comp hU hv hG hw (hF k) (hL k) φ hφ
  exact tendsto_nhds_unique (hleft.congr hk) hright.neg

/-! ### The distance to a vertical axis -/

/-- The regularized radius `(|proj w - z|² + ε²)^{1/2}`, smooth for positive ε. -/
def smoothRadius (z : Space 2) (ε : ℝ) (w : Space 3) : ℝ :=
  Real.sqrt ((w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 + ε ^ 2)

theorem dist_proj (z : Space 2) (w : Space 3) :
    dist (proj w) z = Real.sqrt ((w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, proj, Real.dist_eq, sq_abs]

theorem norm_proj_sub (z : Space 2) (w : Space 3) :
    ‖proj w - z‖ = Real.sqrt ((w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2) := by
  rw [← dist_eq_norm, dist_proj]

theorem radial_zero (z : Space 2) (w : Space 3) :
    radial z w 0 = (w 0 - z 0) / ‖proj w - z‖ := by
  simp [radial, proj, div_eq_inv_mul]

theorem radial_one (z : Space 2) (w : Space 3) :
    radial z w 1 = (w 1 - z 1) / ‖proj w - z‖ := by
  simp [radial, proj, div_eq_inv_mul]

/-- The radial vector has length at most one, also on the axis, where it is zero. -/
theorem radial_le (z : Space 2) (w : Space 3) : ‖radial z w‖ ≤ 1 := by
  rw [radial, norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

theorem hasFDerivAt_smoothRadius (z : Space 2) {ε : ℝ} (hε : 0 < ε) (w : Space 3) :
    HasFDerivAt (smoothRadius z ε)
      ((smoothRadius z ε w)⁻¹ • ((w 0 - z 0) • (EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ) +
        (w 1 - z 1) • (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ))) w := by
  have h0 := ((EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := w)).sub_const (z 0)
  have h1 := ((EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := w)).sub_const (z 1)
  have hq : (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h := (((h0.pow 2).add (h1.pow 2)).add_const (ε ^ 2)).sqrt hq
  refine h.congr_fderiv ?_
  have hs : smoothRadius z ε w ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext t
  simp only [smoothRadius] at hs ⊢
  simp
  field_simp

theorem contDiff_smoothRadius (z : Space 2) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothRadius z ε) := by
  have h0 : ContDiff ℝ 1 fun w : Space 3 => w 0 :=
    (EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 fun w : Space 3 => w 1 :=
    (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).contDiff
  exact ((((h0.sub contDiff_const).pow 2).add ((h1.sub contDiff_const).pow 2)).add
    contDiff_const).sqrt fun w => by positivity

theorem fderiv_smoothRadius_le (z : Space 2) {ε : ℝ} (hε : 0 < ε) (w : Space 3) :
    ‖fderiv ℝ (smoothRadius z ε) w‖ ≤ 1 := by
  rw [(hasFDerivAt_smoothRadius z hε w).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t => ?_
  have hs : 0 < smoothRadius z ε w := Real.sqrt_pos.mpr (by positivity)
  have hsq : smoothRadius z ε w ^ 2 = (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 + ε ^ 2 :=
    Real.sq_sqrt (by positivity)
  have ht : ‖t‖ ^ 2 = t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hmain : |(w 0 - z 0) * t 0 + (w 1 - z 1) * t 1| ≤ smoothRadius z ε w * ‖t‖ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hsq, ht]
    nlinarith [sq_nonneg ((w 0 - z 0) * t 1 - (w 1 - z 1) * t 0),
      mul_nonneg (sq_nonneg ε) (add_nonneg (add_nonneg (sq_nonneg (t 0)) (sq_nonneg (t 1)))
        (sq_nonneg (t 2))),
      mul_nonneg (add_nonneg (sq_nonneg (w 0 - z 0)) (sq_nonneg (w 1 - z 1)))
        (sq_nonneg (t 2))]
  change ‖(smoothRadius z ε w)⁻¹ * ((w 0 - z 0) * t 0 + (w 1 - z 1) * t 1)‖ ≤ _
  rw [norm_mul, norm_inv, Real.norm_of_nonneg hs.le, one_mul, inv_mul_le_iff₀ hs]
  exact hmain

/-- Coefficients of the radius derivative off the axis, set to zero on the axis. -/
def radialCoeff (z : Space 2) (w : Space 3) : Fin 3 → ℝ :=
  ![radial z w 0, radial z w 1, 0]

theorem tendsto_smoothRadius (z : Space 2) (w : Space 3) :
    Tendsto (fun k : ℕ => smoothRadius z (1 / ((k : ℝ) + 1)) w) atTop
      (𝓝 (dist (proj w) z)) := by
  have hc : Continuous fun ε : ℝ => smoothRadius z ε w := by
    unfold smoothRadius
    fun_prop
  have h := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h0 : smoothRadius z 0 w = dist (proj w) z := by
    rw [dist_proj, smoothRadius]
    simp
  rwa [h0] at h

/-- The derivatives of the smooth radii converge at every point. On the axis all of them
vanish in the horizontal directions, in agreement with the convention `radial z w = 0`. -/
theorem tendsto_fderiv_smoothRadius (z : Space 2) (w : Space 3) (i : Fin 3) :
    Tendsto (fun k : ℕ => fderiv ℝ (smoothRadius z (1 / ((k : ℝ) + 1))) w (basisVec i)) atTop
      (𝓝 (radialCoeff z w i)) := by
  have hr := tendsto_smoothRadius z w
  have hcoord : ∀ a : ℝ, (‖proj w - z‖ = 0 → a = 0) →
      Tendsto (fun k : ℕ => (smoothRadius z (1 / ((k : ℝ) + 1)) w)⁻¹ * a) atTop
        (𝓝 (a / ‖proj w - z‖)) := by
    intro a ha
    by_cases h0 : ‖proj w - z‖ = 0
    · simp [ha h0]
    · rw [div_eq_inv_mul]
      rw [dist_eq_norm] at hr
      exact (hr.inv₀ h0).mul_const a
  have hzero : ∀ {i : Fin 2}, ‖proj w - z‖ = 0 → (proj w - z) i = 0 := by
    intro i h
    rw [norm_eq_zero.mp h]
    rfl
  have hd : ∀ k : ℕ, fderiv ℝ (smoothRadius z (1 / ((k : ℝ) + 1))) w (basisVec i) =
      (smoothRadius z (1 / ((k : ℝ) + 1)) w)⁻¹ *
        ((w 0 - z 0) * (basisVec i : Space 3) 0 + (w 1 - z 1) * (basisVec i : Space 3) 1) := by
    intro k
    rw [(hasFDerivAt_smoothRadius z (by positivity) w).fderiv]
    rfl
  simp_rw [hd]
  fin_cases i
  · simpa [basisVec, radialCoeff, radial_zero] using
      hcoord (w 0 - z 0) fun h => by simpa [proj] using hzero (i := 0) h
  · simpa [basisVec, radialCoeff, radial_one] using
      hcoord (w 1 - z 1) fun h => by simpa [proj] using hzero (i := 1) h
  · simp [basisVec, radialCoeff]

/-- Away from the axis the radius is differentiable and its derivative is given by the radial
unit vector. -/
theorem hasFDerivAt_radius {z : Space 2} {w : Space 3} (h : proj w ≠ z) :
    HasFDerivAt (fun w => dist (proj w) z)
      (radial z w 0 • (EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ) +
        radial z w 1 • (EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ)) w := by
  have h0 := ((EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := w)).sub_const (z 0)
  have h1 := ((EuclideanSpace.proj 1 : Space 3 →L[ℝ] ℝ).hasFDerivAt (x := w)).sub_const (z 1)
  have hn : ‖proj w - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hq : (w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2 ≠ 0 := by
    intro hh
    rw [norm_proj_sub, hh, Real.sqrt_zero] at hn
    exact hn rfl
  have hd := ((h0.pow 2).add (h1.pow 2)).sqrt hq
  have he : (fun w => dist (proj w) z) =
      fun w : Space 3 => Real.sqrt ((w 0 - z 0) ^ 2 + (w 1 - z 1) ^ 2) :=
    funext fun w => dist_proj z w
  rw [he]
  refine hd.congr_fderiv ?_
  rw [norm_proj_sub] at hn
  ext t
  rw [radial_zero, radial_one, norm_proj_sub]
  simp
  field_simp

/-- The weak derivative of the distance to a vertical axis. No condition on the preimage of
the axis is needed. -/
theorem weakPartial_radius {U : Set (Space 3)} (hU : IsOpen U) {y : Field 3}
    (hv : ∀ i, LocallyIntegrableOn (fun x => y.val x i) U)
    (hG : ∀ i j, LocallyIntegrableOn (fun x => y.grad x i j) U)
    (hw : weakGradient U y) (z : Space 2) (j : Fin 3) :
    weakPartial U (fun x => dist (proj (y.val x)) z)
      (fun x => radial z (y.val x) 0 * y.grad x 0 j + radial z (y.val x) 1 * y.grad x 1 j) j := by
  have h := weakPartial_limit hU hv (fun i => hG i j) (fun i => weakGradient_iff.mp hw i j)
    (F := fun k => smoothRadius z (1 / ((k : ℝ) + 1)))
    (fun k => contDiff_smoothRadius z (by positivity))
    (fun k w => fderiv_smoothRadius_le z (by positivity) w)
    (tendsto_smoothRadius z) (D := fun i x => radialCoeff z (y.val x) i)
    (Eventually.of_forall fun x i => tendsto_fderiv_smoothRadius z (y.val x) i)
  simpa [Fin.sum_univ_three, radialCoeff] using h

/-! ### Height and radius as a map into the plane -/

/-- The height and the distance to the vertical axis through `z`. -/
def cylMap (z : Space 2) (w : Space 3) : Space 2 := !₂[w 2, dist (proj w) z]

theorem cyl_eq_cylMap (z : Space 2) (w : Space 3) :
    cyl z w = (cylMap z w 0, cylMap z w 1) := rfl

/-- The two rows of the derivative of height and radius, for a matrix `A` and a coefficient
vector `w`. -/
def cylRows (w : Space 2) (A : Mat 3) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fun j => A 2 j, fun j => w 0 * A 0 j + w 1 * A 1 j]

/-- Candidate cylindrical gradient from `y.grad`. The chain rule below
establishes the weak derivative identity under the Sobolev hypotheses. -/
def cylGrad (y : Field 3) (z : Space 2) (x : Space 3) : Matrix (Fin 2) (Fin 3) ℝ :=
  cylRows (radial z (y.val x)) (y.grad x)

theorem cylMap_lipschitz (z : Space 2) : LipschitzWith 1 (cylMap z) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul]
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  have h1 : dist (cylMap z a) (cylMap z b) ^ 2 =
      (a 2 - b 2) ^ 2 + (dist (proj a) z - dist (proj b) z) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, cylMap, Real.dist_eq, sq_abs]
  have h2 : dist a b ^ 2 = (a 2 - b 2) ^ 2 + dist (proj a) (proj b) ^ 2 := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, proj, Real.dist_eq, sq_abs]
    ring
  rw [h1, h2]
  have h3 := abs_dist_sub_le (proj a) (proj b) z
  exact add_le_add_right (sq_le_sq' (by linarith [neg_abs_le (dist (proj a) z - dist (proj b) z)])
    ((le_abs_self _).trans h3)) _

theorem frobenius_sq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem frobenius_row_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    ‖(WithLp.toLp 2 (A i) : Space b)‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_sq, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun i => ∑ j, A i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem frobenius_entry_le {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    ‖A i j‖ ≤ ‖A‖ :=
  (PiLp.norm_apply_le (WithLp.toLp 2 (A i) : Space b) j).trans (frobenius_row_le A i)

/-- The matrix with the rows `∇height` and `∇radius` is not longer than the full matrix. -/
theorem cylRows_le {w : Space 2} (hw : ‖w‖ ≤ 1) (A : Mat 3) : ‖cylRows w A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
    have h := (sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h
  have hj : ∀ j, (w 0 * A 0 j + w 1 * A 1 j) ^ 2 ≤ A 0 j ^ 2 + A 1 j ^ 2 := by
    intro j
    nlinarith [mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ A 0 j ^ 2 + A 1 j ^ 2),
      sq_nonneg (w 0 * A 1 j - w 1 * A 0 j)]
  rw [frobenius_sq, frobenius_sq, Fin.sum_univ_two, Fin.sum_univ_three (f := fun i => ∑ j, A i j ^ 2)]
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib] at h
  change (∑ j, A 2 j ^ 2) + ∑ j, (w 0 * A 0 j + w 1 * A 1 j) ^ 2 ≤ _
  linarith

theorem cylGrad_le (y : Field 3) (z : Space 2) (x : Space 3) : ‖cylGrad y z x‖ ≤ ‖y.grad x‖ :=
  cylRows_le (radial_le z _) _

theorem grad_height_le (y : Field 3) (x : Space 3) :
    ‖(WithLp.toLp 2 (y.grad x 2) : Space 3)‖ ≤ ‖y.grad x‖ :=
  frobenius_row_le _ 2

theorem grad_radius_le (y : Field 3) (z : Space 2) (x : Space 3) :
    ‖(WithLp.toLp 2 fun j => radial z (y.val x) 0 * y.grad x 0 j +
      radial z (y.val x) 1 * y.grad x 1 j : Space 3)‖ ≤ ‖y.grad x‖ :=
  (frobenius_row_le (cylGrad y z x) 1).trans (cylGrad_le y z x)

theorem continuous_cylRows : Continuous fun q : Space 2 × Mat 3 => cylRows q.1 q.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i
  · change Continuous fun q : Space 2 × Mat 3 => q.2 2 j
    fun_prop
  · change Continuous fun q : Space 2 × Mat 3 => q.1 0 * q.2 0 j + q.1 1 * q.2 1 j
    fun_prop

theorem measurable_radial (z : Space 2) : Measurable (radial z) := by
  unfold radial proj
  fun_prop

theorem cylGrad_aestronglyMeasurable {y : Field 3} {μ : Measure (Space 3)}
    (hv : AEStronglyMeasurable y.val μ) (hg : AEStronglyMeasurable y.grad μ) (z : Space 2) :
    AEStronglyMeasurable (cylGrad y z) μ :=
  continuous_cylRows.comp_aestronglyMeasurable
    (((measurable_radial z).comp_aemeasurable hv.aemeasurable).aestronglyMeasurable.prodMk hg)

theorem cylGrad_memLp {y : Field 3} {μ : Measure (Space 3)} {p : ℝ≥0∞}
    (hv : AEStronglyMeasurable y.val μ) (hg : MemLp y.grad p μ) (z : Space 2) :
    MemLp (cylGrad y z) p μ :=
  hg.mono (cylGrad_aestronglyMeasurable hv hg.aestronglyMeasurable z)
    (Eventually.of_forall fun x => cylGrad_le y z x)

theorem cylMap_memLp {y : Field 3} {μ : Measure (Space 3)} [IsFiniteMeasure μ] {p : ℝ≥0∞}
    (hv : MemLp y.val p μ) (z : Space 2) : MemLp (fun x => cylMap z (y.val x)) p μ := by
  refine (hv.norm.add (memLp_const ‖cylMap z 0‖)).mono
    ((cylMap_lipschitz z).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h := (cylMap_lipschitz z).dist_le_mul (y.val x) 0
  rw [NNReal.coe_one, one_mul, dist_zero_right, dist_eq_norm] at h
  have h1 : ‖cylMap z (y.val x)‖ ≤ ‖cylMap z (y.val x) - cylMap z 0‖ + ‖cylMap z 0‖ := by
    simpa using norm_add_le (cylMap z (y.val x) - cylMap z 0) (cylMap z 0)
  exact (h1.trans (add_le_add_left h _)).trans (le_abs_self _)

theorem sobolev_locallyIntegrable {U : Set (Space n)} {p : ℝ} (hp : 1 ≤ p) {y : Field n}
    (hy : sobolev U p y) :
    (∀ i, LocallyIntegrableOn (fun x => y.val x i) U) ∧
      ∀ i j, LocallyIntegrableOn (fun x => y.grad x i j) U := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have h : MemLp (fun x => y.val x i) (.ofReal p) (volume.restrict U) :=
      hy.1.mono ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        hy.1.aestronglyMeasurable) (Eventually.of_forall fun x => PiLp.norm_apply_le (y.val x) i)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable hp')
  · have h : MemLp (fun x => y.grad x i j) (.ofReal p) (volume.restrict U) :=
      hy.2.1.mono ((show Continuous fun A : Mat n => A i j by fun_prop).comp_aestronglyMeasurable
        hy.2.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => frobenius_entry_le (y.grad x) i j)
    exact locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable hp')

/-- The weak derivative of height and radius under local integrability only. -/
theorem weakJacobian_cylMap {U : Set (Space 3)} (hU : IsOpen U) {y : Field 3}
    (hv : ∀ i, LocallyIntegrableOn (fun x => y.val x i) U)
    (hG : ∀ i j, LocallyIntegrableOn (fun x => y.grad x i j) U)
    (hw : weakGradient U y) (z : Space 2) :
    weakJacobian U (fun x => cylMap z (y.val x)) (cylGrad y z) := by
  intro i j
  fin_cases i
  · exact weakGradient_iff.mp hw 2 j
  · exact weakPartial_radius hU hv hG hw z j

/-- All conditions on the map `(height, radius)` in the vector coarea formula, for a continuous
Sobolev field with gradient in `L^p`: continuity, the weak derivative with the two explicit
rows, the pointwise bound and the integrability of the derivative, and the integrability of the
map on compact subsets. -/
theorem cylinder_coarea_data {U : Set (Space 3)} (hU : IsOpen U) {y : Field 3}
    (hc : ContinuousOn y.val U) (hy : sobolev U 1 y) {p : ℝ≥0∞}
    (hg : MemLp y.grad p (volume.restrict U)) (z : Space 2) :
    ContinuousOn (fun x => cylMap z (y.val x)) U ∧
    weakJacobian U (fun x => cylMap z (y.val x)) (cylGrad y z) ∧
    (∀ x, ‖cylGrad y z x‖ ≤ ‖y.grad x‖) ∧
    MemLp (cylGrad y z) p (volume.restrict U) ∧
    ∀ K ⊆ U, IsCompact K → MemLp (fun x => cylMap z (y.val x)) p (volume.restrict K) := by
  have hcF : ContinuousOn (fun x => cylMap z (y.val x)) U :=
    (cylMap_lipschitz z).continuous.comp_continuousOn hc
  obtain ⟨hv, hG⟩ := sobolev_locallyIntegrable le_rfl hy
  refine ⟨hcF, weakJacobian_cylMap hU hv hG hy.2.2 z, cylGrad_le y z,
    cylGrad_memLp hy.1.aestronglyMeasurable hg z, fun K hKU hK => ?_⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcF.mono hKU)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound ((hcF.mono hKU).aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)

end Elastic
