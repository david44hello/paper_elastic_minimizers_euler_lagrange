-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Pasting

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

open scoped ContDiff Convolution

variable {n : ℕ}

/-! ### The integral of a planar Jacobian with one zero boundary value

Let `u`, `v` be continuous on the closure of a bounded open set `U` in the plane with weak
gradients `a`, `b` in `L²(U)`, and let `u` be zero on the frontier. Then the integral of
`a₀ b₁ - a₁ b₀` over `U` is zero. No regularity of the frontier is needed. We truncate `u` near
its zero set, mollify `v`, and use the symmetry of the second derivatives. -/

/-- Dominated convergence with bounds that converge in `L¹`. -/
theorem tendsto_integral_of_L1_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g h : ℕ → X → ℝ} {g₀ h₀ : X → ℝ} (hg : ∀ k, AEStronglyMeasurable (g k) μ)
    (hh : ∀ k, Integrable (h k) μ) (hh₀ : Integrable h₀ μ)
    (hb : ∀ k x, |g k x| ≤ h k x) (hb₀ : ∀ x, |g₀ x| ≤ h₀ x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 (g₀ x)))
    (h1 : Tendsto (fun k => ∫ x, |h k x - h₀ x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, g k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
  let c : ℕ → X → ℝ := fun k x => max (-h₀ x) (min (g k x) (h₀ x))
  have h0 : ∀ x, 0 ≤ h₀ x := fun x => (abs_nonneg _).trans (hb₀ x)
  have hgi : ∀ k, Integrable (g k) μ := fun k =>
    (hh k).mono' (hg k) (Eventually.of_forall (hb k))
  have hcb : ∀ k x, |c k x| ≤ h₀ x := fun k x =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [h0 x]) (min_le_right _ _)⟩
  have hcm : ∀ k, AEStronglyMeasurable (c k) μ := fun k =>
    hh₀.aestronglyMeasurable.neg.sup ((hg k).inf hh₀.aestronglyMeasurable)
  have hci : ∀ k, Integrable (c k) μ := fun k =>
    hh₀.mono' (hcm k) (Eventually.of_forall (hcb k))
  have hA : Tendsto (fun k => ∫ x, c k x ∂μ) atTop (𝓝 (∫ x, g₀ x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence h₀ hcm hh₀
      (fun k => Eventually.of_forall (hcb k)) ?_
    filter_upwards [hlim] with x hx
    have h2 := (tendsto_const_nhds (x := -h₀ x)).max (hx.min (tendsto_const_nhds (x := h₀ x)))
    obtain ⟨h3, h4⟩ := abs_le.mp (hb₀ x)
    rwa [min_eq_left h4, max_eq_right h3] at h2
  have hd : ∀ k x, |g k x - c k x| ≤ |h k x - h₀ x| := by
    intro k x
    obtain ⟨h3, h4⟩ := abs_le.mp (hb k x)
    have h5 := h0 x
    have h6 := le_abs_self (h k x - h₀ x)
    change |g k x - max (-h₀ x) (min (g k x) (h₀ x))| ≤ _
    rcases le_total (g k x) (h₀ x) with h7 | h7
    · rw [min_eq_left h7]
      rcases le_total (-h₀ x) (g k x) with h8 | h8
      · rw [max_eq_right h8, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_left h8, abs_of_nonpos (by linarith)]
        linarith
    · rw [min_eq_right h7, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hB : Tendsto (fun k => ∫ x, (g k x - c k x) ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) h1
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono ((hgi k).sub (hci k)).norm ((hh k).sub hh₀).abs (hd k)
  have h := hB.add hA
  rw [zero_add] at h
  refine h.congr fun k => ?_
  rw [integral_sub (hgi k) (hci k), sub_add_cancel]

/-- Jensen's inequality for the square and the averages of a mollifier. -/
theorem mollify_sq_le (ρ : ContDiffBump (0 : Space n)) {f : Space n → ℝ}
    (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (x : Space n) :
    mollify ρ f x ^ 2 ≤ mollify ρ (fun x => f x ^ 2) x := by
  let η : Space n → ℝ := ρ.normed volume
  have hex : ∀ {g : Space n → ℝ}, Integrable g → Integrable fun t => η t * g (x - t) :=
    fun hg => ρ.hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.continuous_normed hg.locallyIntegrable x
  have he : ∀ g : Space n → ℝ, mollify ρ g x = ∫ t, η t * g (x - t) := fun _ => rfl
  let c : ℝ := mollify ρ f x
  have hηi : Integrable η := ρ.integrable_normed
  have h1 : (∫ t, (2 * c * (η t * f (x - t)) - c ^ 2 * η t)) ≤
      ∫ t, η t * f (x - t) ^ 2 := by
    refine integral_mono (((hex hf).const_mul _).sub (hηi.const_mul _)) (hex hf2) fun t => ?_
    have h2 : 0 ≤ η t := ρ.nonneg_normed t
    change 2 * c * (η t * f (x - t)) - c ^ 2 * η t ≤ η t * f (x - t) ^ 2
    nlinarith [mul_nonneg h2 (sq_nonneg (f (x - t) - c))]
  have h3 : (∫ t, η t) = 1 := ρ.integral_normed
  rw [integral_sub ((hex hf).const_mul _) (hηi.const_mul _), integral_const_mul,
    integral_const_mul, h3, ← he f] at h1
  rw [he fun x => f x ^ 2]
  change c ^ 2 ≤ _
  change 2 * c * c - c ^ 2 * 1 ≤ _ at h1
  linarith

/-- The integral against a fixed square integrable function passes to the limit under
mollification of a square integrable function. -/
theorem tendsto_integral_mul_mollify {F G : Space n → ℝ} (hF : AEStronglyMeasurable F)
    (hF2 : Integrable fun x => F x ^ 2) (hG : Integrable G)
    (hG2 : Integrable fun x => G x ^ 2) :
    Tendsto (fun k => ∫ x, F x * mollify (bump n k) G x) atTop (𝓝 (∫ x, F x * G x)) := by
  have hab : ∀ s t : ℝ, |s * t| ≤ (s ^ 2 + t ^ 2) / 2 := by
    intro s t
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
  refine tendsto_integral_of_L1_bound
    (h := fun k x => (F x ^ 2 + mollify (bump n k) (fun x => G x ^ 2) x) / 2)
    (h₀ := fun x => (F x ^ 2 + G x ^ 2) / 2)
    (fun k => hF.mul (mollify_integrable _ hG).aestronglyMeasurable)
    (fun k => (hF2.add (mollify_integrable _ hG2)).div_const 2) ((hF2.add hG2).div_const 2)
    (fun k x => (hab _ _).trans (by linarith [mollify_sq_le (bump n k) hG hG2 x]))
    (fun x => hab _ _) ?_ ?_
  · filter_upwards [mollify_ae hG] with x hx using hx.const_mul _
  · have h := (mollify_L1 hG2).div_const 2
    rw [zero_div] at h
    refine h.congr fun k => ?_
    rw [← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change |mollify (bump n k) (fun x => G x ^ 2) x - G x ^ 2| / 2 =
      |(F x ^ 2 + mollify (bump n k) (fun x => G x ^ 2) x) / 2 - (F x ^ 2 + G x ^ 2) / 2|
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    congr 1
    ring

/-- The mixed second derivatives of a smooth function are equal. -/
theorem mixed_partial_comm {φ : Space n → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : Fin n) (x : Space n) :
    fderiv ℝ (fun y => fderiv ℝ φ y (basisVec j)) x (basisVec i) =
      fderiv ℝ (fun y => fderiv ℝ φ y (basisVec i)) x (basisVec j) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  have he : ∀ i j : Fin n, fderiv ℝ (fun y => fderiv ℝ φ y (basisVec j)) x (basisVec i) =
      fderiv ℝ (fderiv ℝ φ) x (basisVec i) (basisVec j) := by
    intro i j
    have h := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec j : Space n) x)
    rw [h.fderiv]
    simp
  rw [he i j, he j i]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)) (basisVec i) (basisVec j)

/-- The identity for a truncation of `u` and a smooth function `φ` of the whole space. -/
theorem truncated_wedge_smooth {U : Set (Space 2)} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) {u : Space 2 → ℝ} {a : Fin 2 → Space 2 → ℝ}
    (hu : ContinuousOn u (closure U)) (hz : EqOn u 0 (frontier U))
    (hui : LocallyIntegrableOn u U) (ha : ∀ j, LocallyIntegrableOn (a j) U)
    (hwa : ∀ j, weakPartial U u (a j) j)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ t, |deriv f t| ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ t, |t| < ε → f t = 0)
    {φ : Space 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in U, deriv f (u x) * a 0 x * fderiv ℝ φ x (basisVec 1)) =
      ∫ x in U, deriv f (u x) * a 1 x * fderiv ℝ φ x (basisVec 0) := by
  have hd : ∀ j : Fin 2, ContDiff ℝ ∞ fun x => fderiv ℝ φ x (basisVec j) := fun j =>
    (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h0 := truncated_identity ho hb hu hz (hwa 0) hui (ha 0) hf hL hε hf0 (hd 1)
  have h1 := truncated_identity ho hb hu hz (hwa 1) hui (ha 1) hf hL hε hf0 (hd 0)
  simp_rw [mixed_partial_comm hφ 0 1] at h0
  exact neg_injective (h0.symm.trans h1)

/-- The identity for a truncation of `u`. -/
theorem truncated_wedge {U : Set (Space 2)} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {u v : Space 2 → ℝ} {a b : Fin 2 → Space 2 → ℝ}
    (hu : ContinuousOn u (closure U)) (hv : IntegrableOn v U)
    (hz : EqOn u 0 (frontier U))
    (ha : ∀ j, MemLp (a j) 2 (volume.restrict U))
    (hb' : ∀ j, MemLp (b j) 2 (volume.restrict U))
    (hwa : ∀ j, weakPartial U u (a j) j) (hwb : ∀ j, weakPartial U v (b j) j)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ} (hL : ∀ t, |deriv f t| ≤ L)
    {ε : ℝ} (hε : 0 < ε) (hf0 : ∀ t, |t| < ε → f t = 0) :
    (∫ x in U, deriv f (u x) * a 0 x * b 1 x) = ∫ x in U, deriv f (u x) * a 1 x * b 0 x := by
  have hUm : MeasurableSet U := ho.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have huc : ContinuousOn u U := hu.mono subset_closure
  let K : Set (Space 2) := closure U ∩ {x | ε ≤ |u x|}
  have hKc : IsCompact K := by
    refine hb.isCompact_closure.of_isClosed_subset ?_ inter_subset_left
    exact hu.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hKU : K ⊆ U := by
    rintro x ⟨hx, hxε⟩
    by_contra hxU
    have hfr : x ∈ frontier U := by
      rw [ho.frontier_eq]
      exact ⟨hx, hxU⟩
    have h0 : u x = 0 := hz hfr
    simp only [mem_ofPred_eq, h0, abs_zero] at hxε
    exact absurd hxε (not_le.mpr hε)
  have hd0 : ∀ t, |t| < ε → deriv f t = 0 := by
    intro t ht
    have he : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
      exact hf0 s hs
    rw [he.deriv_eq, deriv_const]
  obtain ⟨δ, hδ, hδU⟩ := hKc.exists_cthickening_subset_open ho hKU
  have hvi : Integrable (U.indicator v) := (integrable_indicator_iff hUm).mpr hv
  have hai : ∀ j, IntegrableOn (a j) U := fun j => (ha j).integrable (by norm_num)
  have hbi : ∀ j, Integrable (U.indicator (b j)) := fun j =>
    (integrable_indicator_iff hUm).mpr ((hb' j).integrable (by norm_num))
  have hbs : ∀ j, Integrable fun x => U.indicator (b j) x ^ 2 := fun j =>
    ((memLp_indicator_iff_restrict hUm.nullMeasurableSet).mpr (hb' j)).integrable_sq
  let F : Fin 2 → Space 2 → ℝ := fun j => U.indicator fun x => deriv f (u x) * a j x
  have hFL : ∀ j, MemLp (F j) 2 volume := by
    intro j
    refine (memLp_indicator_iff_restrict hUm.nullMeasurableSet).mpr ?_
    refine ((ha j).const_mul L).mono (((hf.continuous_deriv (by simp)).comp_continuousOn
      huc).aestronglyMeasurable hUm |>.mul (ha j).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hL (u x)).trans (le_abs_self L)) (norm_nonneg _)
  have hlim : ∀ i j, Tendsto (fun k => ∫ x, F i x * mollify (bump 2 k) (U.indicator (b j)) x)
      atTop (𝓝 (∫ x in U, deriv f (u x) * a i x * b j x)) := by
    intro i j
    have h := tendsto_integral_mul_mollify (hFL i).aestronglyMeasurable (hFL i).integrable_sq
      (hbi j) (hbs j)
    have he : (∫ x, F i x * U.indicator (b j) x) = ∫ x in U, deriv f (u x) * a i x * b j x := by
      rw [← integral_indicator hUm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U <;> simp [F, hx]
    rwa [he] at h
  have hev : ∀ᶠ k in atTop, (∫ x, F 0 x * mollify (bump 2 k) (U.indicator (b 1)) x) =
      ∫ x, F 1 x * mollify (bump 2 k) (U.indicator (b 0)) x := by
    filter_upwards [(bump_rOut 2).eventually_lt_const hδ] with k hk
    have he : ∀ i j, (∫ x, F i x * mollify (bump 2 k) (U.indicator (b j)) x) =
        ∫ x in U, deriv f (u x) * a i x *
          fderiv ℝ (mollify (bump 2 k) (U.indicator v)) x (basisVec j) := by
      intro i j
      rw [← integral_indicator hUm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp only [F, indicator_of_mem hx]
        rcases le_or_gt ε |u x| with hxε | hxε
        · have hball : closedBall x (bump 2 k).rOut ⊆ U :=
            (closedBall_subset_closedBall hk.le).trans
              ((closedBall_subset_cthickening (show x ∈ K from ⟨subset_closure hx, hxε⟩) δ).trans
                hδU)
          rw [fderiv_mollify hUm subset_rfl (hwb j) hvi (bump 2 k) hball]
        · simp only [hd0 _ hxε, zero_mul]
      · simp only [F, indicator_of_notMem hx, zero_mul]
    rw [he 0 1, he 1 0]
    exact truncated_wedge_smooth ho hb hu hz (huc.locallyIntegrableOn hUm)
      (fun j => (hai j).locallyIntegrableOn) hwa hf hL hε hf0 (mollify_contDiff _ hvi)
  exact tendsto_nhds_unique ((hlim 0 1).congr' hev) (hlim 1 0)

/-- **Zero boundary values.** Let `U` be a bounded open set in the plane, let `u` and `v` be
continuous on its closure with weak gradients `a` and `b` in `L²(U)`, and let `u` be zero on
the frontier. Then the integral of `a₀ b₁ - a₁ b₀` over `U` is zero. -/
theorem zero_wedge {U : Set (Space 2)} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    {u v : Space 2 → ℝ} {a b : Fin 2 → Space 2 → ℝ}
    (hu : ContinuousOn u (closure U)) (hv : ContinuousOn v (closure U))
    (hz : EqOn u 0 (frontier U))
    (ha : ∀ j, MemLp (a j) 2 (volume.restrict U))
    (hb' : ∀ j, MemLp (b j) 2 (volume.restrict U))
    (hwa : ∀ j, weakPartial U u (a j) j) (hwb : ∀ j, weakPartial U v (b j) j) :
    (∫ x in U, a 0 x * b 1 x) = ∫ x in U, a 1 x * b 0 x := by
  have hUm : MeasurableSet U := ho.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hint : ∀ {w : Space 2 → ℝ}, ContinuousOn w (closure U) → IntegrableOn w U := fun hw =>
    (hw.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  obtain ⟨L, hL⟩ := profile_deriv_bdd
  have hLk : ∀ k t, |deriv (trunc k) t| ≤ L := fun k t => by rw [trunc_deriv]; exact hL _
  have hab : ∀ i j, Integrable (fun x => a i x * b j x) (volume.restrict U) := fun i j =>
    (ha i).integrable_mul (hb' j)
  have hlim : ∀ i j, Tendsto (fun k => ∫ x in U, deriv (trunc k) (u x) * a i x * b j x) atTop
      (𝓝 (∫ x in U, a i x * b j x)) := by
    intro i j
    refine tendsto_integral_of_dominated_convergence (fun x => L * |a i x * b j x|) (fun k => ?_)
      ((hab i j).abs.const_mul L) (fun k => Eventually.of_forall fun x => ?_) ?_
    · exact ((((trunc_contDiff k).continuous_deriv (by simp)).comp_aestronglyMeasurable
        (hint hu).aestronglyMeasurable).mul (ha i).aestronglyMeasurable).mul
        (hb' j).aestronglyMeasurable
    · rw [mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (hLk k (u x)) (abs_nonneg _)
    · have h0 := weakPartial_zero_set ho hb hu hz (hwa i) (hint hu)
        ((ha i).integrable (by norm_num))
      filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem hUm] with x hx hxU
      have h := ((trunc_deriv_tendsto (u x)).mul_const (a i x)).mul_const (b j x)
      by_cases hux : u x = 0
      · simp [hux, hx hxU hux]
      · simpa [hux] using h
  refine tendsto_nhds_unique (hlim 0 1) ((hlim 1 0).congr fun k => ?_)
  exact (truncated_wedge ho hb hu (hint hv) hz ha hb' hwa hwb (trunc_contDiff k) (hLk k)
    (ε := 1 / ((k : ℝ) + 1)) (by positivity) (trunc_zero k)).symm

end Elastic
