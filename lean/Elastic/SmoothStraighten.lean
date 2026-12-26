-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

/-!
# Interpolation between a local coordinate and the identity

Let `F` be smooth near `0` in the plane, with `F 0 = 0` and derivative `1` at `0`, and suppose
that `F` commutes near `0` with a rotation `z ↦ w z`. Then `F` agrees near `0` with a smooth
diffeomorphism of the plane that commutes with the rotation and is the identity outside a given
disc.

The diffeomorphism is `H z = z + β (z / r) (F z - z)` with a fixed radial cutoff `β` and small `r`.
The difference `F - id` has Lipschitz constant `δ` on the disc of radius `2 r`, and `δ → 0` as
`r → 0`. So `H - id` has Lipschitz constant `δ (1 + 2 C)`, where `C` is the Lipschitz constant
of `β`, and `H` is a Lipschitz perturbation of the identity.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff
namespace Elastic

/-! ### The radial cutoff -/

/-- A smooth radial function that is `1` on the unit disc and `0` where `2 ≤ ‖z‖ ^ 2`. -/
def radialCutoff (z : ℂ) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2)

lemma radialCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n radialCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma radialCutoff_nonneg (z : ℂ) : 0 ≤ radialCutoff z := Real.smoothTransition.nonneg _

lemma radialCutoff_le_one (z : ℂ) : radialCutoff z ≤ 1 := Real.smoothTransition.le_one _

lemma radialCutoff_eq_one {z : ℂ} (hz : ‖z‖ ≤ 1) : radialCutoff z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg z]

lemma radialCutoff_eq_zero {z : ℂ} (hz : 2 ≤ ‖z‖ ^ 2) : radialCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma radialCutoff_eq_zero_of_two_le {z : ℂ} (hz : 2 ≤ ‖z‖) : radialCutoff z = 0 :=
  radialCutoff_eq_zero (by nlinarith)

lemma radialCutoff_congr {z z' : ℂ} (h : ‖z‖ = ‖z'‖) : radialCutoff z = radialCutoff z' := by
  simp only [radialCutoff, h]

lemma radialCutoff_lipschitz : ∃ C : ℝ≥0, LipschitzWith C radialCutoff := by
  refine ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ((1 : ℕ∞) : ℕ∞ω)) ?_
    radialCutoff_contDiff (by simp)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => ?_
  apply radialCutoff_eq_zero_of_two_le
  rw [mem_closedBall_zero_iff, not_le] at hz
  exact hz.le

/-! ### The perturbation -/

/-- The cut-off perturbation at scale `r`. -/
def cutoffPerturbation (r : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := radialCutoff (r⁻¹ • z) • φ z

lemma cutoffPerturbation_eq {r : ℝ} (hr : 0 < r) (φ : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ r) :
    cutoffPerturbation r φ z = φ z := by
  have h1 : ‖r⁻¹ • z‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr]
    linarith
  rw [cutoffPerturbation, radialCutoff_eq_one h1, one_smul]

lemma radialCutoff_scaled_eq_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 2 * r ≤ ‖z‖) :
    radialCutoff (r⁻¹ • z) = 0 := by
  apply radialCutoff_eq_zero_of_two_le
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
  linarith

lemma cutoffPerturbation_eq_zero {r : ℝ} (hr : 0 < r) (φ : ℂ → ℂ) {z : ℂ} (hz : 2 * r ≤ ‖z‖) :
    cutoffPerturbation r φ z = 0 := by
  rw [cutoffPerturbation, radialCutoff_scaled_eq_zero hr hz, zero_smul]

/-- If `φ 0 = 0` and `φ` has Lipschitz constant `δ` on the disc of radius `2 r`, then the cut-off
perturbation has Lipschitz constant `δ (1 + 2 C)` on the whole plane, uniformly in `r`. -/
lemma cutoffPerturbation_lipschitz {r : ℝ} (hr : 0 < r) {φ : ℂ → ℂ} {C δ : ℝ≥0}
    (hC : LipschitzWith C radialCutoff) (h0 : φ 0 = 0)
    (hφ : LipschitzOnWith δ φ (ball 0 (2 * r))) :
    LipschitzWith (δ * (1 + 2 * C)) (cutoffPerturbation r φ) := by
  have hmem0 : (0 : ℂ) ∈ ball (0 : ℂ) (2 * r) := mem_ball_self (by positivity)
  have key : ∀ x y : ℂ, y ∈ ball (0 : ℂ) (2 * r) →
      ‖cutoffPerturbation r φ x - cutoffPerturbation r φ y‖ ≤ (δ * (1 + 2 * C) : ℝ) * ‖x - y‖ := by
    intro x y hy
    have hφy : ‖φ y‖ ≤ δ * (2 * r) := by
      have h1 := hφ.dist_le_mul y hy 0 hmem0
      rw [h0, dist_zero_right, dist_zero_right] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hy).le δ.2)
    have hβ : |radialCutoff (r⁻¹ • x) - radialCutoff (r⁻¹ • y)| ≤ C * (r⁻¹ * ‖x - y‖) := by
      have h1 := hC.dist_le_mul (r⁻¹ • x) (r⁻¹ • y)
      rwa [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, norm_inv,
        Real.norm_of_nonneg hr.le] at h1
    have hsecond : ‖(radialCutoff (r⁻¹ • x) - radialCutoff (r⁻¹ • y)) • φ y‖
        ≤ (δ * (2 * C) : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |radialCutoff (r⁻¹ • x) - radialCutoff (r⁻¹ • y)| * ‖φ y‖
          ≤ (C * (r⁻¹ * ‖x - y‖)) * (δ * (2 * r)) :=
            mul_le_mul hβ hφy (norm_nonneg _) (by positivity)
        _ = (δ * (2 * C) : ℝ) * ‖x - y‖ := by field_simp
    by_cases hx : x ∈ ball (0 : ℂ) (2 * r)
    · have hfirst : ‖radialCutoff (r⁻¹ • x) • (φ x - φ y)‖ ≤ δ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg _)]
        have h1 := hφ.dist_le_mul x hx y hy
        rw [dist_eq_norm, dist_eq_norm] at h1
        calc radialCutoff (r⁻¹ • x) * ‖φ x - φ y‖ ≤ 1 * ‖φ x - φ y‖ :=
              mul_le_mul_of_nonneg_right (radialCutoff_le_one _) (norm_nonneg _)
          _ ≤ δ * ‖x - y‖ := by rw [one_mul]; exact h1
      have hsplit : cutoffPerturbation r φ x - cutoffPerturbation r φ y =
          radialCutoff (r⁻¹ • x) • (φ x - φ y) +
            (radialCutoff (r⁻¹ • x) - radialCutoff (r⁻¹ • y)) • φ y := by
        simp only [cutoffPerturbation, smul_sub, sub_smul]
        abel
      rw [hsplit]
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ δ * ‖x - y‖ + (δ * (2 * C) : ℝ) * ‖x - y‖ := add_le_add hfirst hsecond
        _ = _ := by ring
    · rw [mem_ball_zero_iff, not_lt] at hx
      have hsplit : cutoffPerturbation r φ x - cutoffPerturbation r φ y =
          (radialCutoff (r⁻¹ • x) - radialCutoff (r⁻¹ • y)) • φ y := by
        simp only [cutoffPerturbation, radialCutoff_scaled_eq_zero hr hx, zero_smul, sub_smul]
      rw [hsplit]
      refine hsecond.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact mul_le_mul_of_nonneg_left (by linarith) δ.2
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  push_cast
  by_cases hy : y ∈ ball (0 : ℂ) (2 * r)
  · exact key x y hy
  by_cases hx : x ∈ ball (0 : ℂ) (2 * r)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact key y x hx
  · rw [mem_ball_zero_iff, not_lt] at hx hy
    rw [cutoffPerturbation_eq_zero hr φ hx, cutoffPerturbation_eq_zero hr φ hy, sub_zero, norm_zero]
    positivity

/-- The cut-off perturbation is as smooth as `φ` is on the disc of radius `2 r`. -/
lemma cutoffPerturbation_contDiff {n : ℕ∞} {r : ℝ} (hr : 0 < r) {φ : ℂ → ℂ}
    (hφ : ∀ z ∈ ball (0 : ℂ) (2 * r), ContDiffAt ℝ n φ z) :
    ContDiff ℝ n (cutoffPerturbation r φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ ball (0 : ℂ) (2 * r)
  · exact ((radialCutoff_contDiff.comp (contDiff_const_smul r⁻¹)).contDiffAt).smul (hφ z hz)
  · rw [mem_ball_zero_iff, not_lt] at hz
    have hopen : IsOpen {u : ℂ | 2 < ‖r⁻¹ • u‖ ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hmem : z ∈ {u : ℂ | 2 < ‖r⁻¹ • u‖ ^ 2} := by
      have h1 : 2 ≤ ‖r⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
        linarith
      simp only [mem_ofPred_eq]
      nlinarith
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with u hu
    rw [cutoffPerturbation, radialCutoff_eq_zero (le_of_lt hu), zero_smul]

/-! ### Lipschitz perturbations of the identity -/

/-- A `C^n` perturbation of the identity of the plane with Lipschitz constant below `1` has a
global inverse, and the inverse is `C^n`. -/
lemma exists_contDiff_inverse_of_lipschitz {n : ℕ∞} (hn : n ≠ 0) {ψ : ℂ → ℂ} {K : ℝ≥0}
    (hK : K < 1) (hψ : ContDiff ℝ n ψ) (hlip : LipschitzWith K ψ) :
    ∃ G : ℂ → ℂ, ContDiff ℝ n G ∧ Function.LeftInverse G (fun z => z + ψ z) ∧
      Function.RightInverse G (fun z => z + ψ z) := by
  have hn' : ((n : ℕ∞) : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have happ : ApproximatesLinearOn (fun z => z + ψ z)
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ K := by
    intro x _ y _
    have h1 := hlip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : x + ψ x - (y + ψ y) -
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) = ψ x - ψ y := by
      simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
      ring
    rw [h2]
    exact h1
  have hconst : Subsingleton ℂ ∨
      K < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl]
      exact ContinuousLinearMap.nnNorm_id
    rw [h1, inv_one]
    exact hK
  let e : ℂ ≃ₜ ℂ := happ.toHomeomorph _ hconst
  have he : (e : ℂ → ℂ) = fun z => z + ψ z := rfl
  have hsmall : ∀ a, ‖-fderiv ℝ ψ a‖ < 1 := fun a => by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ hlip).trans_lt (by exact_mod_cast hK)
  have hderiv : ∀ a, HasFDerivAt e
      ((ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub _ (hsmall a)) : ℂ ≃L[ℝ] ℂ) :
        ℂ →L[ℝ] ℂ) a := by
    intro a
    have h1 : HasFDerivAt (fun z => z + ψ z) (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ ψ a) a :=
      (hasFDerivAt_id a).add (hψ.differentiable hn' a).hasFDerivAt
    rw [he]
    convert h1 using 1
    ext v
    simp [ContinuousLinearEquiv.unitsEquiv_apply, Units.val_oneSub]
  have hsmooth : ContDiff ℝ n (e : ℂ → ℂ) := by
    rw [he]
    exact contDiff_id.add hψ
  exact ⟨e.symm, e.contDiff_symm hderiv hsmooth, e.symm_apply_apply, e.apply_symm_apply⟩

/-! ### The interpolation -/

/-- Interpolation in the class `C^n`, `1 ≤ n ≤ ∞`, for a map that is `C^n` near `0`. -/
theorem smooth_straighten_of_order {n : ℕ∞} (hn : n ≠ 0) {F : ℂ → ℂ} (hF0 : F 0 = 0)
    (hF : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ n F z)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ) 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hFw : ∀ᶠ z in 𝓝 0, F (w * z) = w * F z) {R : ℝ} (hR : 0 < R) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ n H ∧ ContDiff ℝ n G ∧
      Function.LeftInverse G H ∧ Function.RightInverse G H ∧
      H =ᶠ[𝓝 0] F ∧ (∀ z, R ≤ ‖z‖ → H z = z) ∧ ∀ z, H (w * z) = w * H z := by
  have hn' : ((n : ℕ∞) : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  obtain ⟨C, hC⟩ := radialCutoff_lipschitz
  let φ : ℂ → ℂ := fun z => F z - z
  have hφ0 : φ 0 = 0 := by simp [φ, hF0]
  let δ : ℝ≥0 := (2 * (1 + 2 * C))⁻¹
  have hδ : 0 < δ := by positivity
  have hδC : δ * (1 + 2 * C) < 1 := by
    have h1 : δ * (1 + 2 * C) = 2⁻¹ := by
      simp only [δ]
      field_simp
    rw [h1]
    exact inv_lt_one_of_one_lt₀ one_lt_two
  have hstrict : HasStrictFDerivAt φ
      (ContinuousLinearMap.id ℝ ℂ - ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hF.self_of_nhds.hasStrictFDerivAt hd hn').sub (hasStrictFDerivAt_id 0)
  obtain ⟨s, hs, hsφ⟩ := hstrict.exists_lipschitzOnWith_of_nnNorm_lt δ (by simpa using hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hF.and (hFw.and hs))
  let r : ℝ := min (ρ / 2) (R / 2)
  have hr : 0 < r := by positivity
  have hrρ : 2 * r ≤ ρ := by linarith [min_le_left (ρ / 2) (R / 2)]
  have hrR : 2 * r ≤ R := by linarith [min_le_right (ρ / 2) (R / 2)]
  have hsub : ball (0 : ℂ) (2 * r) ⊆ ball 0 ρ := ball_subset_ball hrρ
  have hφsmooth : ∀ z ∈ ball (0 : ℂ) (2 * r), ContDiffAt ℝ n φ z := fun z hz =>
    (hball z (hsub hz)).1.sub contDiffAt_id
  have hφlip : LipschitzOnWith δ φ (ball 0 (2 * r)) :=
    hsφ.mono fun z hz => (hball z (hsub hz)).2.2
  have hψ := cutoffPerturbation_contDiff hr hφsmooth
  obtain ⟨G, hG, hleft, hright⟩ := exists_contDiff_inverse_of_lipschitz hn hδC hψ
    (cutoffPerturbation_lipschitz hr hC hφ0 hφlip)
  refine ⟨fun z => z + cutoffPerturbation r φ z, G, contDiff_id.add hψ, hG, hleft, hright,
    ?_, ?_, ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    rw [cutoffPerturbation_eq hr φ (mem_ball_zero_iff.1 hz).le]
    simp [φ]
  · intro z hz
    simp only [cutoffPerturbation_eq_zero hr φ (hrR.trans hz), add_zero]
  · intro z
    have hnorm : ‖w * z‖ = ‖z‖ := by rw [norm_mul, hw, one_mul]
    by_cases hz : z ∈ ball (0 : ℂ) (2 * r)
    · have hcut : radialCutoff (r⁻¹ • (w * z)) = radialCutoff (r⁻¹ • z) :=
        radialCutoff_congr (by rw [norm_smul, norm_smul, hnorm])
      simp only [cutoffPerturbation, hcut, φ, (hball z (hsub hz)).2.1]
      simp only [Complex.real_smul]
      ring
    · rw [mem_ball_zero_iff, not_lt] at hz
      simp only [cutoffPerturbation_eq_zero hr φ hz,
        cutoffPerturbation_eq_zero hr φ (hz.trans hnorm.ge), add_zero]

/-- Interpolation between a smooth coordinate near `0` and the identity outside a disc, in the
class of smooth diffeomorphisms of the plane that commute with a rotation. -/
theorem smooth_straighten {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ) 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hFw : ∀ᶠ z in 𝓝 0, F (w * z) = w * F z) {R : ℝ} (hR : 0 < R) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G H ∧ Function.RightInverse G H ∧
      H =ᶠ[𝓝 0] F ∧ (∀ z, R ≤ ‖z‖ → H z = z) ∧ ∀ z, H (w * z) = w * H z :=
  smooth_straighten_of_order (n := ⊤) (by simp) hF0 hF hd hw hFw hR

/-- Smoothness of `F` at all points near `0` is necessary: it follows from agreement near `0` with
a smooth map. The condition `ContDiffAt ℝ ∞ F 0` alone is weaker, because there the neighborhood
of `0` may depend on the order of the derivatives. -/
lemma eventually_contDiffAt_of_eventuallyEq {F H : ℂ → ℂ} (hH : ContDiff ℝ ∞ H)
    (hHF : H =ᶠ[𝓝 0] F) : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z :=
  hHF.eventuallyEq_nhds.mono fun _ hz => hH.contDiffAt.congr_of_eventuallyEq hz.symm

/-- If `F` is only assumed to satisfy `ContDiffAt ℝ ∞ F 0`, the interpolation exists in every
class `C^k` with finite `k ≥ 1`. -/
theorem smooth_straighten_of_contDiffAt {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : ContDiffAt ℝ ∞ F 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ) 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hFw : ∀ᶠ z in 𝓝 0, F (w * z) = w * F z) {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : k ≠ 0) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ k H ∧ ContDiff ℝ k G ∧
      Function.LeftInverse G H ∧ Function.RightInverse G H ∧
      H =ᶠ[𝓝 0] F ∧ (∀ z, R ≤ ‖z‖ → H z = z) ∧ ∀ z, H (w * z) = w * H z := by
  have hFk : ContDiffAt ℝ (k : ℕ∞ω) F 0 := hF.of_le (by exact_mod_cast le_top)
  exact smooth_straighten_of_order (n := (k : ℕ∞)) (by exact_mod_cast hk) hF0
    (hFk.eventually (by exact_mod_cast ENat.natCast_ne_top k)) hd hw hFw hR

/-- The same as `smooth_straighten` for a map that is real analytic at `0`. -/
theorem smooth_straighten_of_analyticAt {F : ℂ → ℂ} (hF0 : F 0 = 0) (hF : AnalyticAt ℝ F 0)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ) 0) {w : ℂ} (hw : ‖w‖ = 1)
    (hFw : ∀ᶠ z in 𝓝 0, F (w * z) = w * F z) {R : ℝ} (hR : 0 < R) :
    ∃ H G : ℂ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧
      Function.LeftInverse G H ∧ Function.RightInverse G H ∧
      H =ᶠ[𝓝 0] F ∧ (∀ z, R ≤ ‖z‖ → H z = z) ∧ ∀ z, H (w * z) = w * H z :=
  smooth_straighten hF0 (hF.eventually_analyticAt.mono fun _ hz => hz.contDiffAt) hd hw hFw hR

end Elastic
