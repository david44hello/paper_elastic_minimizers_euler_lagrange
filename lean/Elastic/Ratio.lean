-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- Ratio.lean - the smooth radial function that attaches the solid torus in Proposition 4.1, Step 3.
-- version 0.10 - The function, its strictly decreasing ratio and the smooth inverse of the ratio.
public import Elastic.Definitions
public import Elastic.RadialProfile

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff
namespace Elastic

/-- `L(u) = χ(u) + (1 - χ(u)) u (1 - u)⁶`. -/
def ratioProfile (χ : ℝ → ℝ) (u : ℝ) : ℝ := χ u + (1 - χ u) * (u * (1 - u) ^ 6)

/-- A smooth function that is one near zero, equals `u (1 - u)⁶` from one half on, is positive
on `[0,1)`, and for which `L(u) / u` has negative derivative on `(0,1)`. -/
structure RatioProfile (L : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ L
  one : L =ᶠ[𝓝 0] fun _ => 1
  outer : ∀ u, 1 / 2 ≤ u → L u = u * (1 - u) ^ 6
  pos : ∀ u ∈ Ico (0 : ℝ) 1, 0 < L u
  deriv_neg : ∀ u ∈ Ioo (0 : ℝ) 1, deriv (fun x => L x / x) u < 0

section Construction

variable {χ : ℝ → ℝ}

theorem ratioProfile_contDiff (hχ : RadialCutoff χ) : ContDiff ℝ ∞ (ratioProfile χ) := by
  have h := hχ.smooth
  unfold ratioProfile
  fun_prop

theorem ratioProfile_one (hχ : RadialCutoff χ) : ratioProfile χ =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [hχ.one] with u hu
  simp [ratioProfile, hu]

theorem ratioProfile_outer (hχ : RadialCutoff χ) {u : ℝ} (hu : 1 / 2 ≤ u) :
    ratioProfile χ u = u * (1 - u) ^ 6 := by
  simp [ratioProfile, hχ.zero u hu]

theorem ratioProfile_pos (hχ : RadialCutoff χ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < ratioProfile χ u := by
  obtain ⟨hu0, hu1⟩ := hu
  rcases hu0.eq_or_lt with rfl | hu0
  · simp [ratioProfile, hχ.at_zero]
  have hw : 0 < u * (1 - u) ^ 6 := mul_pos hu0 (pow_pos (by linarith) 6)
  have h0 := hχ.nonneg u
  have h1 := hχ.le_one hu0.le
  unfold ratioProfile
  rcases h0.eq_or_lt with h | h
  · rw [← h]; linarith
  · have := mul_nonneg (sub_nonneg.2 h1) hw.le
    linarith

/-- The derivative of `L(u) / u = χ/u + (1 - χ)(1 - u)⁶`. -/
theorem hasDerivAt_ratioProfile_div (hχ : RadialCutoff χ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x => ratioProfile χ x / x)
      (deriv χ u * (1 / u - (1 - u) ^ 6) - (χ u / u ^ 2 + 6 * (1 - χ u) * (1 - u) ^ 5)) u := by
  have hd : HasDerivAt χ (deriv χ u) u :=
    (hχ.smooth.differentiable (by simp)).differentiableAt.hasDerivAt
  have hp : HasDerivAt (fun x : ℝ => (1 - x) ^ 6) (6 * (1 - u) ^ 5 * (-1)) u := by
    simpa using ((hasDerivAt_id' u).const_sub 1).fun_pow 6
  have h := (hd.add ((hd.const_sub 1).mul ((hasDerivAt_id u).mul hp))).div (hasDerivAt_id u) hu
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  · simp only [id_eq, Pi.add_apply, Pi.mul_apply]
    field_simp
    ring
  · simp [ratioProfile]

theorem deriv_ratioProfile_div_neg (hχ : RadialCutoff χ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (fun x => ratioProfile χ x / x) u < 0 := by
  obtain ⟨hu0, hu1⟩ := hu
  rw [(hasDerivAt_ratioProfile_div hχ hu0.ne').deriv]
  have hd : deriv χ u ≤ 0 := hχ.antitone.deriv_nonpos
  have h0 := hχ.nonneg u
  have h1 := hχ.le_one hu0.le
  have hinv : 1 ≤ 1 / u := (one_le_div hu0).2 hu1.le
  have hpow : (1 - u) ^ 6 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hfirst : deriv χ u * (1 / u - (1 - u) ^ 6) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hd (by linarith)
  have h5 : 0 < (1 - u) ^ 5 := pow_pos (by linarith) 5
  have hsecond : 0 < χ u / u ^ 2 + 6 * (1 - χ u) * (1 - u) ^ 5 := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simpa using h5
    · have ha : 0 < χ u / u ^ 2 := by positivity
      have hb : 0 ≤ 6 * (1 - χ u) * (1 - u) ^ 5 :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 h1)) h5.le
      linarith
  linarith

theorem ratioProfile_spec (hχ : RadialCutoff χ) : RatioProfile (ratioProfile χ) where
  smooth := ratioProfile_contDiff hχ
  one := ratioProfile_one hχ
  outer _ hu := ratioProfile_outer hχ hu
  pos _ hu := ratioProfile_pos hχ hu
  deriv_neg _ hu := deriv_ratioProfile_div_neg hχ hu

theorem ratioProfile_exists : ∃ L, RatioProfile L :=
  let ⟨χ, hχ⟩ := radialCutoff_exists
  ⟨ratioProfile χ, ratioProfile_spec hχ⟩

end Construction

namespace RatioProfile

variable {L : ℝ → ℝ}

theorem at_zero (hL : RatioProfile L) : L 0 = 1 := hL.one.self_of_nhds

theorem contDiffAt_div (hL : RatioProfile L) {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => L x / x) u :=
  hL.smooth.contDiffAt.div contDiffAt_id hu

theorem strictAntiOn (hL : RatioProfile L) :
    StrictAntiOn (fun x => L x / x) (Ioo (0 : ℝ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · exact fun u hu => (hL.contDiffAt_div hu.1.ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    exact hL.deriv_neg u hu

theorem div_pos (hL : RatioProfile L) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < L u / u :=
  _root_.div_pos (hL.pos u ⟨hu.1.le, hu.2⟩) hu.1

theorem div_outer (hL : RatioProfile L) {u : ℝ} (hu : 1 / 2 ≤ u) : L u / u = (1 - u) ^ 6 := by
  rw [hL.outer u hu, mul_div_cancel_left₀ _ (by linarith : u ≠ 0)]

/-- Every value `r ≥ (1 - R)⁶` is taken by `L(u) / u` at exactly one point of `(0,R]`. -/
theorem existsUnique_div_eq (hL : RatioProfile L) {R r : ℝ} (hR : R ∈ Ioo (1 / 2 : ℝ) 1)
    (hr : (1 - R) ^ 6 ≤ r) : ∃! u, u ∈ Ioc 0 R ∧ L u / u = r := by
  obtain ⟨hR0, hR1⟩ := hR
  have hRpos : 0 < R := by linarith
  have hcont : ContinuousOn (fun u => L u - u * r) (Icc 0 R) := by
    have := hL.smooth.continuous
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (L R - R * r) (L 0 - 0 * r) := by
    rw [hL.at_zero, hL.outer R hR0.le]
    refine ⟨?_, by norm_num⟩
    have := mul_le_mul_of_nonneg_left hr hRpos.le
    linarith
  obtain ⟨u, hu, hzu⟩ := intermediate_value_Icc' hRpos.le hcont hzero
  have hzu' : L u - u * r = 0 := hzu
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [hL.at_zero] at hzu'
    norm_num at hzu'
  have hupos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
  have heq : L u / u = r := by
    rw [div_eq_iff hu0]
    linarith
  refine ⟨u, ⟨⟨hupos, hu.2⟩, heq⟩, ?_⟩
  rintro v ⟨hv, hvr⟩
  exact hL.strictAntiOn.injOn ⟨hv.1, hv.2.trans_lt hR1⟩ ⟨hupos, hu.2.trans_lt hR1⟩
    (hvr.trans heq.symm)

/-- `L(u) / u` maps `(0,1)` bijectively onto `(0,∞)`. -/
theorem existsUnique_div_eq_of_pos (hL : RatioProfile L) {r : ℝ} (hr : 0 < r) :
    ∃! u, u ∈ Ioo (0 : ℝ) 1 ∧ L u / u = r := by
  have ht : 0 < min (1 / 4) r := lt_min (by norm_num) hr
  have ht4 : min (1 / 4) r ≤ 1 / 4 := min_le_left _ _
  have hR : 1 - min (1 / 4) r ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle : (1 - (1 - min (1 / 4) r)) ^ 6 ≤ r := by
    rw [sub_sub_cancel]
    exact (pow_le_of_le_one ht.le (by linarith) (by norm_num)).trans (min_le_right _ _)
  obtain ⟨u, ⟨hu, hur⟩, -⟩ := hL.existsUnique_div_eq hR hle
  refine ⟨u, ⟨⟨hu.1, hu.2.trans_lt hR.2⟩, hur⟩, ?_⟩
  rintro v ⟨hv, hvr⟩
  exact hL.strictAntiOn.injOn hv ⟨hu.1, hu.2.trans_lt hR.2⟩ (hvr.trans hur.symm)

theorem bijOn (hL : RatioProfile L) :
    BijOn (fun x => L x / x) (Ioo (0 : ℝ) 1) (Ioi 0) := by
  refine ⟨fun u hu => hL.div_pos hu, hL.strictAntiOn.injOn, fun r hr => ?_⟩
  obtain ⟨u, ⟨hu, hur⟩, -⟩ := hL.existsUnique_div_eq_of_pos hr
  exact ⟨u, hu, hur⟩

/-- A left inverse of the ratio with values in `(0,1)` is smooth near each value. -/
theorem contDiffAt_inverse (hL : RatioProfile L) {G : ℝ → ℝ}
    (hG : ∀ u ∈ Ioo (0 : ℝ) 1, G (L u / u) = u) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ G (L u / u) := by
  have hf : ContDiffAt ℝ ∞ (fun x => L x / x) u := hL.contDiffAt_div hu.1.ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hd := ((hf.differentiableAt hn).hasDerivAt).hasFDerivAt_equiv (hL.deriv_neg u hu).ne
  have hinv := hf.to_localInverse hd hn
  refine hinv.congr_of_eventuallyEq ?_
  refine (hf.hasStrictFDerivAt hd hn).localInverse_unique ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx using hG x hx

/-- The inverse of `L(u) / u : (0,1) → (0,∞)` is smooth on `(0,∞)`. -/
theorem exists_smooth_inverse (hL : RatioProfile L) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ ∞ G (Ioi 0) ∧
      (∀ r, 0 < r → G r ∈ Ioo (0 : ℝ) 1 ∧ L (G r) / G r = r) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, G (L u / u) = u) ∧
      (∀ r, 0 < r → HasDerivAt G (deriv (fun x => L x / x) (G r))⁻¹ r) ∧
      StrictAntiOn G (Ioi 0) ∧
      ∀ R ∈ Ioo (1 / 2 : ℝ) 1, ∀ r, (1 - R) ^ 6 ≤ r → G r ≤ R := by
  have hex : ∀ r : ℝ, ∃ u, 0 < r → u ∈ Ioo (0 : ℝ) 1 ∧ L u / u = r := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨u, hu, -⟩ := hL.existsUnique_div_eq_of_pos hr
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose G hG using hex
  have hleft : ∀ u ∈ Ioo (0 : ℝ) 1, G (L u / u) = u := fun u hu =>
    hL.strictAntiOn.injOn (hG _ (hL.div_pos hu)).1 hu (hG _ (hL.div_pos hu)).2
  have hsmooth : ∀ r, 0 < r → ContDiffAt ℝ ∞ G r := by
    intro r hr
    have h := hL.contDiffAt_inverse hleft (hG r hr).1
    rwa [(hG r hr).2] at h
  refine ⟨G, fun r hr => (hsmooth r hr).contDiffWithinAt, hG, hleft, ?_, ?_, ?_⟩
  · intro r hr
    have hd : HasDerivAt (fun x => L x / x) (deriv (fun x => L x / x) (G r)) (G r) :=
      ((hL.contDiffAt_div (hG r hr).1.1.ne').differentiableAt (by simp)).hasDerivAt
    refine hd.of_local_left_inverse (hsmooth r hr).continuousAt
      (hL.deriv_neg _ (hG r hr).1).ne ?_
    filter_upwards [Ioi_mem_nhds hr] with s hs using (hG s hs).2
  · intro r hr s hs hrs
    refine (hL.strictAntiOn.lt_iff_gt (hG r hr).1 (hG s hs).1).1 ?_
    rwa [(hG r hr).2, (hG s hs).2]
  · intro R hR r hr
    have hr0 : 0 < r := (pow_pos (by linarith [hR.2]) 6).trans_le hr
    refine (hL.strictAntiOn.le_iff_ge ⟨by linarith [hR.1], hR.2⟩ (hG r hr0).1).1 ?_
    rwa [(hG r hr0).2, hL.div_outer hR.1.le]

end RatioProfile

/-- The function used to attach the solid torus. -/
theorem exists_ratio_function : ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (L =ᶠ[𝓝 0] fun _ => 1) ∧
    (∀ u, 1 / 2 ≤ u → L u = u * (1 - u) ^ 6) ∧
    (∀ u ∈ Ico (0 : ℝ) 1, 0 < L u) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, deriv (fun x => L x / x) u < 0) ∧
    StrictAntiOn (fun x => L x / x) (Ioo (0 : ℝ) 1) := by
  obtain ⟨L, hL⟩ := ratioProfile_exists
  exact ⟨L, hL.smooth, hL.one, hL.outer, hL.pos, hL.deriv_neg, hL.strictAntiOn⟩

end Elastic
