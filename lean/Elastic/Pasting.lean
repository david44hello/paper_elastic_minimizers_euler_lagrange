-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.CylDerivative

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

open scoped ContDiff

variable {n : ℕ}

/-! ### Extension by zero of a Sobolev function with zero boundary values

Let `u` be continuous on the closure of a bounded open set `U`, zero on the frontier, with an
integrable weak partial derivative `g` on `U`. We show that the extension of `u` by zero has
the extension of `g` by zero as its weak partial derivative on the whole space. The proof uses
smooth truncations `f ∘ u` with `f` zero near `0`. Such a truncation is supported in a compact
subset of `U`, so that a cutoff function removes the boundary. -/

/-- A smooth cutoff function that is one near a compact subset of an open set. -/
theorem exists_cutoff {K U : Set (Space n)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ η : Space n → ℝ, test U η ∧ ∀ x ∈ K, η =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨η, h1, -, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hts : tsupport η ⊆ cthickening δ K := by
    rw [tsupport, h3]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨η, ⟨h1, hK.cthickening.of_isClosed_subset (isClosed_tsupport η) hts,
    hts.trans hδU⟩, fun x hx => ?_⟩
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hδ) K hx)]
    with t ht
  exact (h4 t).mp (thickening_subset_cthickening _ _ ht)

/-- The chain rule for a scalar function. -/
theorem weakPartial_scalar_comp {U : Set (Space n)} (hU : IsOpen U) {u g : Space n → ℝ}
    {j : Fin n} (hu : LocallyIntegrableOn u U) (hg : LocallyIntegrableOn g U)
    (hw : weakPartial U u g j) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ}
    (hL : ∀ t, |deriv f t| ≤ L) :
    weakPartial U (fun x => f (u x)) (fun x => deriv f (u x) * g x) j := by
  let P : Space 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hd : ∀ w : Space 1, HasFDerivAt (fun w : Space 1 => f (w 0)) (deriv f (w 0) • P) w :=
    fun w => ((hf.differentiable (by simp)) (w 0)).hasDerivAt.comp_hasFDerivAt w P.hasFDerivAt
  have hP : ‖P‖ ≤ 1 := by
    refine P.opNorm_le_bound zero_le_one fun w => ?_
    rw [one_mul]
    exact EuclideanSpace.norm_eq w ▸ Real.le_sqrt_of_sq_le (by simp [P])
  have h := weakPartial_comp hU (v := fun x => WithLp.toLp 2 fun _ : Fin 1 => u x)
    (G := fun _ => g) (j := j) (fun _ => hu) (fun _ => hg) (fun _ => hw)
    (F := fun w : Space 1 => f (w 0)) (hf.comp P.contDiff) (L := L) (fun w => by
      rw [(hd w).fderiv, norm_smul]
      calc ‖deriv f (w 0)‖ * ‖P‖ ≤ ‖deriv f (w 0)‖ * 1 :=
            mul_le_mul_of_nonneg_left hP (norm_nonneg _)
        _ ≤ L := by rw [mul_one]; exact hL _)
  have he : (fun x => ∑ i : Fin 1, fderiv ℝ (fun w : Space 1 => f (w 0))
      (WithLp.toLp 2 fun _ : Fin 1 => u x) (basisVec i) * g x) =
      fun x => deriv f (u x) * g x := by
    funext x
    rw [(hd _).fderiv]
    simp [P, basisVec]
  rwa [he] at h

/-- For a function `f` that is zero near `0` the truncation `f ∘ u` has compact support in `U`.
So the integration by parts identity holds for all test functions of the whole space. -/
theorem truncated_identity {U : Set (Space n)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u g : Space n → ℝ} {j : Fin n} (hc : ContinuousOn u (closure U))
    (h0 : EqOn u 0 (frontier U)) (hw : weakPartial U u g j)
    (hu : LocallyIntegrableOn u U) (hg : LocallyIntegrableOn g U)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ t, |deriv f t| ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ t, |t| < ε → f t = 0)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in U, f (u x) * fderiv ℝ φ x (basisVec j)) =
      -∫ x in U, deriv f (u x) * g x * φ x := by
  let K : Set (Space n) := closure U ∩ {x | ε ≤ |u x|}
  have hKc : IsCompact K := by
    refine hb.isCompact_closure.of_isClosed_subset ?_ inter_subset_left
    exact hc.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hKU : K ⊆ U := by
    rintro x ⟨hx, hxε⟩
    by_contra hxU
    have hfr : x ∈ frontier U := by
      rw [hU.frontier_eq]
      exact ⟨hx, hxU⟩
    have hz : u x = 0 := h0 hfr
    simp only [mem_ofPred_eq, hz, abs_zero] at hxε
    exact absurd hxε (not_le.mpr hε)
  have hd0 : ∀ t, |t| < ε → deriv f t = 0 := by
    intro t ht
    have he : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact hf0 s hs
    rw [he.deriv_eq, deriv_const]
  obtain ⟨η, hη, hη1⟩ := exists_cutoff hKc hU hKU
  have ht : test U fun x => η x * φ x :=
    ⟨hη.1.mul hφ, hη.2.1.mul_right, (tsupport_mul_subset_left).trans hη.2.2⟩
  have h := weakPartial_scalar_comp hU hu hg hw hf hL _ ht
  have hcase : ∀ x ∈ U, x ∈ K ∨ |u x| < ε := fun x hx =>
    (le_or_gt ε |u x|).imp (fun hh => ⟨subset_closure hx, hh⟩) id
  have hl : (∫ x in U, f (u x) * fderiv ℝ (fun x => η x * φ x) x (basisVec j)) =
      ∫ x in U, f (u x) * fderiv ℝ φ x (basisVec j) := by
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    rcases hcase x hx with hxK | hxε
    · have he : (fun x => η x * φ x) =ᶠ[𝓝 x] φ := by
        filter_upwards [hη1 x hxK] with t ht
        rw [ht, one_mul]
      simp only [he.fderiv_eq]
    · simp only [hf0 _ hxε, zero_mul]
  have hr : (∫ x in U, deriv f (u x) * g x * (η x * φ x)) =
      ∫ x in U, deriv f (u x) * g x * φ x := by
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    rcases hcase x hx with hxK | hxε
    · simp only [(hη1 x hxK).self_of_nhds, one_mul]
    · simp only [hd0 _ hxε, zero_mul]
  rwa [hl, hr] at h

/-! ### The truncation profile -/

/-- A smooth function that is `0` for `t ^ 2 ≤ 1` and equals `t` for `t ^ 2 ≥ 2`. -/
def profile (t : ℝ) : ℝ := t * Real.smoothTransition (t ^ 2 - 1)

theorem profile_contDiff : ContDiff ℝ ∞ profile :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

theorem profile_zero {t : ℝ} (ht : t ^ 2 ≤ 1) : profile t = 0 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem profile_id {t : ℝ} (ht : 2 ≤ t ^ 2) : profile t = t := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem profile_abs_le (t : ℝ) : |profile t| ≤ |t| := by
  rw [profile, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem profile_deriv_one {t : ℝ} (ht : 2 < t ^ 2) : deriv profile t = 1 := by
  have he : profile =ᶠ[𝓝 t] id := by
    filter_upwards [(isOpen_lt continuous_const (continuous_pow 2)).mem_nhds ht] with s hs
    exact profile_id (le_of_lt hs)
  rw [he.deriv_eq, deriv_id]

theorem profile_deriv_zero : deriv profile 0 = 0 := by
  have he : profile =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    have hm : {s : ℝ | s ^ 2 < 1} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt (continuous_pow 2) continuous_const).mem_nhds (by simp)
    filter_upwards [hm] with s hs
    exact profile_zero (le_of_lt hs)
  rw [he.deriv_eq, deriv_const]

theorem profile_deriv_bdd : ∃ L, ∀ t, |deriv profile t| ≤ L := by
  have hcont : Continuous (deriv profile) := profile_contDiff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact (hC t ht).trans (le_max_left _ _)
  · have h2 : 2 < t ^ 2 := by
      by_contra hh
      exact ht ⟨by nlinarith, by nlinarith⟩
    rw [profile_deriv_one h2, abs_one]
    exact le_max_right _ _

/-- The profile at scale `1 / (k + 1)`. -/
def trunc (k : ℕ) (t : ℝ) : ℝ := profile (((k : ℝ) + 1) * t) / ((k : ℝ) + 1)

theorem trunc_contDiff (k : ℕ) : ContDiff ℝ 1 (trunc k) :=
  ((profile_contDiff.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).div_const _

theorem trunc_deriv (k : ℕ) (t : ℝ) : deriv (trunc k) t = deriv profile (((k : ℝ) + 1) * t) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => ((k : ℝ) + 1) * t) ((k : ℝ) + 1) t := by
    simpa using (hasDerivAt_id t).const_mul ((k : ℝ) + 1)
  have h2 := (((profile_contDiff.differentiable (by simp)) (((k : ℝ) + 1) * t)).hasDerivAt.comp t
    h1).div_const ((k : ℝ) + 1)
  have h3 : HasDerivAt (trunc k) _ t := h2
  rw [h3.deriv, mul_div_cancel_right₀ _ hk]

theorem trunc_zero (k : ℕ) (t : ℝ) (ht : |t| < 1 / ((k : ℝ) + 1)) : trunc k t = 0 := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have h1 : |((k : ℝ) + 1) * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hk]
    rw [lt_div_iff₀ hk] at ht
    linarith
  rw [trunc, profile_zero ((sq_le_one_iff_abs_le_one _).mpr h1), zero_div]

theorem trunc_abs_le (k : ℕ) (t : ℝ) : |trunc k t| ≤ |t| := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  rw [trunc, abs_div, abs_of_pos hk, div_le_iff₀ hk]
  refine (profile_abs_le _).trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hk, mul_comm]

theorem trunc_large {t : ℝ} (ht : t ≠ 0) : ∀ᶠ k : ℕ in atTop, 2 < (((k : ℝ) + 1) * t) ^ 2 := by
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * |t|) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const
      (abs_pos.mpr ht)
  filter_upwards [h1.eventually_gt_atTop 2] with k hk
  have h2 : (((k : ℝ) + 1) * t) ^ 2 = (((k : ℝ) + 1) * |t|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  rw [h2]
  nlinarith

theorem trunc_tendsto (t : ℝ) : Tendsto (fun k => trunc k t) atTop (𝓝 t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine tendsto_const_nhds.congr fun k => ?_
    simp [trunc, profile]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [trunc_large ht] with k hk
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [trunc, profile_id hk.le, mul_div_cancel_left₀ _ hk0]

theorem trunc_deriv_tendsto (t : ℝ) :
    Tendsto (fun k => deriv (trunc k) t) atTop (𝓝 (if t = 0 then 0 else 1)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine tendsto_const_nhds.congr fun k => ?_
    simp [trunc_deriv, profile_deriv_zero]
  · rw [ite_eq_right ht]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [trunc_large ht] with k hk
    rw [trunc_deriv, profile_deriv_one hk]

/-! ### The limit -/

/-- The identity for test functions of the whole space, with the derivative set to zero on the
zero set of `u`. -/
theorem limit_identity {U : Set (Space n)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u g : Space n → ℝ} {j : Fin n} (hc : ContinuousOn u (closure U))
    (h0 : EqOn u 0 (frontier U)) (hw : weakPartial U u g j)
    (hu : IntegrableOn u U) (hg : IntegrableOn g U)
    {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ x in U, u x * fderiv ℝ φ x (basisVec j)) =
      -∫ x in U, (if u x = 0 then 0 else 1) * g x * φ x := by
  obtain ⟨L, hL⟩ := profile_deriv_bdd
  have hdφ : Continuous fun x => fderiv ℝ φ x (basisVec j) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A, hA⟩ := hdφ.bounded_above_of_compact_support (hφc.fderiv_apply ℝ _)
  obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hid : ∀ k, (∫ x in U, trunc k (u x) * fderiv ℝ φ x (basisVec j)) =
      -∫ x in U, deriv (trunc k) (u x) * g x * φ x := fun k =>
    truncated_identity hU hb hc h0 hw hu.locallyIntegrableOn hg.locallyIntegrableOn
      (trunc_contDiff k) (fun t => by rw [trunc_deriv]; exact hL _)
      (ε := 1 / ((k : ℝ) + 1)) (by positivity) (trunc_zero k) hφ
  have hleft : Tendsto (fun k => ∫ x in U, trunc k (u x) * fderiv ℝ φ x (basisVec j)) atTop
      (𝓝 (∫ x in U, u x * fderiv ℝ φ x (basisVec j))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u x| * A) (fun k => ?_)
      (hu.abs.mul_const A) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (trunc_tendsto (u x)).mul_const _)
    · exact ((trunc_contDiff k).continuous.comp_aestronglyMeasurable
        hu.aestronglyMeasurable).mul hdφ.aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (trunc_abs_le k (u x)) (hA x) (norm_nonneg _) (abs_nonneg _)
  have hright : Tendsto (fun k => ∫ x in U, deriv (trunc k) (u x) * g x * φ x) atTop
      (𝓝 (∫ x in U, (if u x = 0 then 0 else 1) * g x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => L * |g x| * B) (fun k => ?_)
      ((hg.abs.const_mul L).mul_const B) (fun k => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ((trunc_deriv_tendsto (u x)).mul_const _).mul_const _)
    · exact ((((trunc_contDiff k).continuous_deriv (by simp)).comp_aestronglyMeasurable
        hu.aestronglyMeasurable).mul hg.aestronglyMeasurable).mul
        hφ.continuous.aestronglyMeasurable
    · have h1 : |deriv (trunc k) (u x)| ≤ L := by rw [trunc_deriv]; exact hL _
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (hB x) (norm_nonneg _)
        (mul_nonneg ((abs_nonneg _).trans h1) (abs_nonneg _))
  exact tendsto_nhds_unique (hleft.congr hid) hright.neg

/-- The weak derivative is zero almost everywhere on the zero set of `u`. -/
theorem weakPartial_zero_set {U : Set (Space n)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u g : Space n → ℝ} {j : Fin n} (hc : ContinuousOn u (closure U))
    (h0 : EqOn u 0 (frontier U)) (hw : weakPartial U u g j)
    (hu : IntegrableOn u U) (hg : IntegrableOn g U) :
    ∀ᵐ x, x ∈ U → u x = 0 → g x = 0 := by
  let c : ℝ → ℝ := fun t => if t = 0 then 0 else 1
  have hcm : Measurable c :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hcb : ∀ t, ‖c t‖ ≤ 1 := by
    intro t
    by_cases ht : t = 0 <;> simp [c, ht]
  have hcg : IntegrableOn (fun x => c (u x) * g x) U :=
    hg.bdd_mul (hcm.comp_aemeasurable hu.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => hcb (u x))
  have hdiff : IntegrableOn (fun x => g x - c (u x) * g x) U := hg.sub hcg
  have h := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hdiff.locallyIntegrableOn (fun φ hφ hφc hφU => by
      obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
      have hmul : ∀ {f : Space n → ℝ}, IntegrableOn f U → IntegrableOn (fun x => f x * φ x) U :=
        fun hf => hf.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
      have h1 := hw φ ⟨hφ, hφc, hφU⟩
      rw [limit_identity hU hb hc h0 hw hu hg hφ hφc] at h1
      have h2 : (∫ x in U, c (u x) * g x * φ x) = ∫ x in U, g x * φ x := neg_injective h1
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hh => hx (hφU hh), zero_smul]]
      calc (∫ x in U, φ x • (g x - c (u x) * g x))
          = ∫ x in U, (g x * φ x - c (u x) * g x * φ x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only [smul_eq_mul]
            ring
        _ = 0 := by rw [integral_sub (hmul hg) (hmul hcg), h2, sub_self])
  filter_upwards [h] with x hx hxU hux
  have := hx hxU
  simpa [c, hux] using this

/-- **Extension by zero.** Let `u` be continuous on the closure of the bounded open set `U` and
zero on its frontier, and let `g` be its weak `j`-th partial derivative on `U`, with `u` and `g`
integrable on `U`. Then the extension of `g` by zero is the weak `j`-th partial derivative of
the extension of `u` by zero on the whole space. -/
theorem weakPartial_indicator {U : Set (Space n)} (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {u g : Space n → ℝ} {j : Fin n} (hc : ContinuousOn u (closure U))
    (h0 : EqOn u 0 (frontier U)) (hw : weakPartial U u g j)
    (hu : IntegrableOn u U) (hg : IntegrableOn g U) :
    weakPartial univ (U.indicator u) (U.indicator g) j := by
  intro φ hφ
  have hext : ∀ f ψ : Space n → ℝ,
      (∫ x in univ, U.indicator f x * ψ x) = ∫ x in U, f x * ψ x := by
    intro f ψ
    rw [setIntegral_univ, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U <;> simp [hx]
  rw [hext u fun x => fderiv ℝ φ x (basisVec j), hext g φ,
    limit_identity hU hb hc h0 hw hu hg hφ.1 hφ.2.1]
  congr 1
  refine setIntegral_congr_ae hU.measurableSet ?_
  filter_upwards [weakPartial_zero_set hU hb hc h0 hw hu hg] with x hx hxU
  by_cases hux : u x = 0
  · simp [hux, hx hxU hux]
  · simp [hux]

end Elastic
