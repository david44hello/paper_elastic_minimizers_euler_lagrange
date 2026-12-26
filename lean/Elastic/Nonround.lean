-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Obstructed

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### The bodies are not round balls

Two points of a round ball of radius at most `R` at distance `d` have a whole ball of radius
`d ^ 2 / (8 R)` around their midpoint inside that round ball. The bodies with small gaps all
contain the same two points, but their gaps close around the midpoint. -/

/-- Uniform convexity of round balls, with an explicit radius around the midpoint. -/
theorem ball_midpoint_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a u v : E} {r R : ℝ} (hrR : r ≤ R) (hu : u ∈ ball a r) (hv : v ∈ ball a r) :
    ball (midpoint ℝ u v) (dist u v ^ 2 / (8*R)) ⊆ ball a r := by
  have hu' : ‖u - a‖ < r := mem_ball_iff_norm.mp hu
  have hv' : ‖v - a‖ < r := mem_ball_iff_norm.mp hv
  have hr : 0 < r := (norm_nonneg _).trans_lt hu'
  have hR : 0 < R := hr.trans_le hrR
  have hd : dist u v < 2*r := by
    have h := dist_triangle_right u v a
    have h1 := mem_ball.mp hu
    have h2 := mem_ball.mp hv
    linarith
  have hd0 : 0 ≤ dist u v := dist_nonneg
  have hmid : dist (midpoint ℝ u v) a = ‖(u - a) + (v - a)‖ / 2 := by
    have h : midpoint ℝ u v - a = (2:ℝ)⁻¹ • ((u - a) + (v - a)) := by
      rw [midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hpar := parallelogram_law_with_norm ℝ (u - a) (v - a)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm u v] at hpar
  have hsq : dist (midpoint ℝ u v) a ^ 2 ≤ r^2 - dist u v ^ 2 / 4 := by
    rw [hmid]
    nlinarith [norm_nonneg (u - a), norm_nonneg (v - a)]
  have hle : dist u v ^ 2 / (8*R) ≤ dist u v ^ 2 / (8*r) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hmul : dist u v ^ 2 / (8*r) * (8*r) = dist u v ^ 2 := div_mul_cancel₀ _ (by positivity)
  apply ball_subset_ball'
  refine (add_le_add_left hle _).trans ?_
  by_contra hn
  have hN : 0 ≤ dist (midpoint ℝ u v) a := dist_nonneg
  have hk : dist u v ^ 2 / (8*r) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlt : r - dist u v ^ 2 / (8*r) < dist (midpoint ℝ u v) a := by linarith [not_le.mp hn]
  have hsq' := pow_lt_pow_left₀ hlt (sub_nonneg.mpr hk) two_ne_zero
  nlinarith [sq_nonneg (dist u v ^ 2 / (8*r))]

/-- The radius of a nonempty round ball in space is at most that of a closed ball around
the origin which contains it. -/
theorem radius_le_of_ball_subset {a : Space 3} {r R : ℝ} (hr : 0 < r)
    (h : ball a r ⊆ closedBall (0:Space 3) R) : r ≤ R := by
  have hc : closedBall a r ⊆ closedBall (0:Space 3) R := by
    rw [← closure_ball a hr.ne']
    exact closure_minimal h isClosed_closedBall
  let w : Space 3 := r • basisVec 0
  have hw : ‖w‖ = r := by simp [w, basisVec, norm_smul, abs_of_pos hr]
  have h1 : ‖a + w‖ ≤ R := by
    simpa using hc (show a + w ∈ closedBall a r by simp [hw])
  have h2 : ‖a - w‖ ≤ R := by
    simpa using hc (show a - w ∈ closedBall a r by simp [hw])
  have h3 : ‖(a + w) - (a - w)‖ ≤ ‖a + w‖ + ‖a - w‖ := norm_sub_le _ _
  have h4 : (a + w) - (a - w) = (2:ℝ) • w := by module
  rw [h4, norm_smul, hw, Real.norm_of_nonneg (by norm_num)] at h3
  linarith

theorem band_open : IsOpen band :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_cyl 0)

/-- The points of the half-plane of angle zero, by radius and height. -/
def flatPoint (r : ℝ) : Space 3 := !₂[r, 0, 0]

theorem flatPoint_angle {r : ℝ} (hr : 0 < r) : angleAbs (flatPoint r) = 0 := by
  simp [angleAbs, flatPoint, Complex.arg_ofReal_of_nonneg hr.le]

theorem flatPoint_band {r : ℝ} (hr : r ∈ Ioo (4/5:ℝ) (17/20)) : flatPoint r ∈ band := by
  have hr0 : 0 < r := lt_trans (by norm_num) hr.1
  have h : cyl 0 (flatPoint r) = (0,r) := by
    simp [cyl, proj, flatPoint, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sqrt_sq hr0.le]
  change cyl 0 (flatPoint r) ∈ box
  rw [h]
  exact ⟨by norm_num, hr⟩

theorem flatPoint_continuous : Continuous flatPoint := by
  unfold flatPoint
  fun_prop

theorem flatPoint_injective : Function.Injective flatPoint := by
  intro r s h
  simpa [flatPoint] using congrArg (fun z : Space 3 => z 0) h

/-- Off the vertical coordinate plane `x 1 = 0` the angle does not vanish. -/
theorem angleAbs_pos {z : Space 3} (hz : z 1 ≠ 0) : 0 < angleAbs z := by
  refine abs_pos.mpr fun h => hz ?_
  simpa using (Complex.arg_eq_zero_iff.mp h).2

/-- Each point of the band is a limit of points of the band with nonzero angle. -/
theorem exists_angle_pos {z : Space 3} {N : Set (Space 3)} (hN : N ∈ 𝓝 z) :
    ∃ w ∈ N, 0 < angleAbs w := by
  by_cases hz : z 1 = 0
  · have hc : Continuous fun s : ℝ => z + s • basisVec 1 := by fun_prop
    have ht : Tendsto (fun s : ℝ => z + s • basisVec 1) (𝓝[≠] 0) (𝓝 z) := by
      have h := hc.tendsto 0
      rw [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨s,hs,hs0⟩ := ((ht.eventually hN).and self_mem_nhdsWithin).exists
    refine ⟨_,hs,angleAbs_pos ?_⟩
    simpa [basisVec, hz] using hs0
  · exact ⟨z,mem_of_mem_nhds hN,angleAbs_pos hz⟩

variable {F g : Space 3 → Space 3}

/-- Arbitrarily close to a point over the band there are points over the band with
nonzero angle. No injectivity of `F` off the tube is needed. -/
theorem exists_source_angle_pos (hg : ContinuousOn g tubeRegion) (hinv : tubeInverse F g)
    {m : Space 3} (hm : F m ∈ band) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w ∈ ball m ρ, F w ∈ band ∧ 0 < angleAbs (F w) := by
  have hnhds : tubeRegion ∈ 𝓝 (F m) := mem_of_superset (band_open.mem_nhds hm) band_inside
  have hgm : g (F m) = m := hinv.2 m (band_inside hm)
  have hcont : ContinuousAt g (F m) := hg.continuousAt hnhds
  have hball : g ⁻¹' ball m ρ ∈ 𝓝 (F m) :=
    hcont.preimage_mem_nhds (by rw [hgm]; exact ball_mem_nhds m hρ)
  obtain ⟨z,⟨hz,hzb⟩,ha⟩ := exists_angle_pos (inter_mem hball (band_open.mem_nhds hm))
  have hFz : F (g z) = z := hinv.1 z (band_inside hzb)
  exact ⟨g z,hz,by rwa [hFz],by rwa [hFz]⟩

/-- Two distinct points over the part of the band of angle zero whose midpoint lies
over the band. They belong to every body with a positive gap. -/
theorem exists_flat_pair (hF : Continuous F) (hg : ContinuousOn g tubeRegion)
    (hinv : tubeInverse F g) :
    ∃ u v : Space 3, u ≠ v ∧ (F u ∈ band ∧ angleAbs (F u) = 0) ∧
      (F v ∈ band ∧ angleAbs (F v) = 0) ∧ F (midpoint ℝ u v) ∈ band := by
  let c : ℝ := 33/40
  have hc : c ∈ Ioo (4/5:ℝ) (17/20) := by norm_num [c]
  have hflat : ∀ s ∈ Ioo (4/5:ℝ) (17/20), F (g (flatPoint s)) = flatPoint s :=
    fun s hs => hinv.1 _ (band_inside (flatPoint_band hs))
  have hlift : ∀ s ∈ Ioo (4/5:ℝ) (17/20),
      F (g (flatPoint s)) ∈ band ∧ angleAbs (F (g (flatPoint s))) = 0 := by
    intro s hs
    rw [hflat s hs]
    exact ⟨flatPoint_band hs,flatPoint_angle (lt_trans (by norm_num) hs.1)⟩
  have hgc : ContinuousAt (fun s => g (flatPoint s)) c :=
    ContinuousAt.comp (f := flatPoint) (hg.continuousAt
      (mem_of_superset (band_open.mem_nhds (flatPoint_band hc)) band_inside))
      flatPoint_continuous.continuousAt
  have hmid : ContinuousAt (fun s => F (midpoint ℝ (g (flatPoint c)) (g (flatPoint s)))) c := by
    refine hF.continuousAt.comp ?_
    simp only [midpoint_eq_smul_add]
    exact (continuousAt_const.add hgc).const_smul (⅟2 : ℝ)
  have hev : ∀ᶠ s in 𝓝 c, F (midpoint ℝ (g (flatPoint c)) (g (flatPoint s))) ∈ band := by
    refine hmid.eventually_mem (band_open.mem_nhds ?_)
    rw [midpoint_self]
    exact (hlift c hc).1
  have hev' : ∀ᶠ s in 𝓝[≠] c, F (midpoint ℝ (g (flatPoint c)) (g (flatPoint s))) ∈ band ∧
      s ∈ Ioo (4/5:ℝ) (17/20) :=
    (hev.and (isOpen_Ioo.mem_nhds hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,⟨hs,hsI⟩,hsc⟩ := (hev'.and self_mem_nhdsWithin).exists
  refine ⟨g (flatPoint c),g (flatPoint s),?_,hlift c hc,hlift s hsI,hs⟩
  intro h
  have h' := congrArg F h
  rw [hflat c hc,hflat s hsI] at h'
  exact hsc (flatPoint_injective h').symm

/-- For a fixed reference map no body with a sufficiently small gap is a round ball. -/
theorem not_round (hF : Continuous F) (hg : ContinuousOn g tubeRegion)
    (hinv : tubeInverse F g) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ e : ℝ, 0 < e → e < ε → ∀ U V : Set (Space 3),
      cuts V e → U = F ⁻¹' V → U ⊆ closedBall (0:Space 3) R →
      ∀ (a : Space 3) (r : ℝ), U ≠ ball a r := by
  obtain ⟨u,v,huv,hu,hv,hm⟩ := exists_flat_pair hF hg hinv
  have hd : 0 < dist u v := dist_pos.mpr huv
  by_cases hR : 0 < R
  · obtain ⟨w,hw,hwb,hwa⟩ := exists_source_angle_pos hg hinv hm
      (show 0 < dist u v ^ 2 / (8*R) by positivity)
    refine ⟨angleAbs (F w),hwa,?_⟩
    intro e he heε U V hcut hU hUQ a r hball
    have hmem : ∀ x, F x ∈ band ∧ angleAbs (F x) = 0 → x ∈ ball a r := by
      intro x hx
      rw [← hball, hU, mem_preimage, (hcut.1 _ hx.1).1, hx.2]
      exact he
    have hr : 0 < r := pos_of_mem_ball (hmem u hu)
    have hwU : w ∈ U := by
      rw [hball]
      exact ball_midpoint_subset (radius_le_of_ball_subset hr (hball ▸ hUQ))
        (hmem u hu) (hmem v hv) hw
    rw [hU, mem_preimage, (hcut.1 _ hwb).1] at hwU
    exact lt_asymm hwU heε
  · refine ⟨1,one_pos,?_⟩
    intro e he _ U V hcut hU hUQ a r hball
    have hx : u ∈ ball a r := by
      rw [← hball, hU, mem_preimage, (hcut.1 _ hu.1).1, hu.2]
      exact he
    exact hR ((pos_of_mem_ball hx).trans_le
      (radius_le_of_ball_subset (pos_of_mem_ball hx) (hball ▸ hUQ)))

end Elastic
