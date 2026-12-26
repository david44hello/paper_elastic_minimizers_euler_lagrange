-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.NoGap

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### The boundary values without a gap do not extend to a homeomorphism

Remark 7.1, last assertion. The body is `U = F ⁻¹' V`, where `V` is a ball without the closed tube
around the unit circle. Suppose that a homeomorphism of `closure U` onto `closure V` agrees with
`F` on the frontier of `U`, and let `j` be its inverse. The flat disc of radius `3/4` at height
zero lies in `closure V`, and its boundary circle lies on the tube. The map `j` lifts this disc,
and the prescribed inverse `g` on the tube lifts the annulus between the radii `3/4` and `33/40`.
Both lifts agree on the common circle and avoid the image of the unit circle under `g`. Together
they fill a longitude, which is impossible. -/

variable {p R : ℝ} {F g : Space 3 → Space 3}

/-- The distance from the unit circle on the plane of height zero. -/
theorem infDist_horizontal_zero (v : Space 2) :
    infDist (horizontal 0 v) coreCircle = |‖v‖ - 1| := by
  rw [infDist_coreCircle (horizontal_cyl 0 v), zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]

theorem norm_horizontal_zero (v : Space 2) : ‖horizontal 0 v‖ = ‖v‖ := by
  have h0 : horizontal 0 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  have h := (horizontal_isometry 0).dist_eq v 0
  rwa [h0, dist_zero_right, dist_zero_right] at h

/-- The open disc of radius `3/4` lies in the ball without the tube. -/
theorem open_disc_off_tube (hR : 3 < R) :
    MapsTo (horizontal 0) (ball (0 : Space 2) (3/4)) (ball 0 R \ tubeRegion) := by
  intro v hv
  have hn : ‖v‖ < 3/4 := mem_ball_zero_iff.mp hv
  refine ⟨mem_ball_zero_iff.mpr (by rw [norm_horizontal_zero]; linarith), fun ht => ?_⟩
  have ht' : infDist (horizontal 0 v) coreCircle ≤ 1/4 := ht
  rw [infDist_horizontal_zero] at ht'
  linarith [(abs_le.mp ht').1]

/-- The closed disc of radius `3/4` lies in the closure of the ball without the tube. -/
theorem closed_disc_in_closure (hR : 3 < R) :
    MapsTo (horizontal 0) (closedBall (0 : Space 2) (3/4)) (closure (ball 0 R \ tubeRegion)) := by
  rw [← closure_ball (0 : Space 2) (by norm_num : (3/4 : ℝ) ≠ 0)]
  exact (open_disc_off_tube hR).closure (horizontal_isometry 0).continuous

/-- The annulus between the radii `3/4` and `33/40` lies in the tube. -/
theorem annulus_in_tube {v : Space 2} (h : 3/4 ≤ ‖v‖) (h' : ‖v‖ ≤ 33/40) :
    horizontal 0 v ∈ tubeRegion := by
  change infDist (horizontal 0 v) coreCircle ≤ 1/4
  rw [infDist_horizontal_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The prescribed inverse maps the points of the tube that are limits of outside points to the
frontier of the body. -/
theorem inverse_in_frontier {V : Set (Space 3)} (hinv : tubeInverse F g)
    (hcov : closure (V \ tubeRegion) ⊆ F '' closure (F ⁻¹' (V \ tubeRegion)))
    {x : Space 3} (ht : x ∈ tubeRegion) (hx : x ∈ closure (V \ tubeRegion)) :
    g x ∈ frontier (F ⁻¹' (V \ tubeRegion)) := by
  obtain ⟨w,hw,hwx⟩ := hcov hx
  have hgw : g x = w := by
    rw [← hwx]
    exact hinv.2 w (by rw [hwx]; exact ht)
  refine ⟨by rw [hgw]; exact hw, fun hi => ?_⟩
  have hU : g x ∈ F ⁻¹' (V \ tubeRegion) := interior_subset hi
  rw [mem_preimage, hinv.1 x ht] at hU
  exact hU.2 ht

/-- There is no continuous map of the closed target into the closed body that inverts `F` on the
frontier of the body. Injectivity is not needed. -/
theorem no_boundary_inverse (hF : Continuous F) (hinv : tubeInverse F g)
    (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g) (hR : 3 < R)
    (hcov : closure (ball 0 R \ tubeRegion) ⊆ F '' closure (F ⁻¹' (ball 0 R \ tubeRegion))) :
    ¬ ∃ j : Space 3 → Space 3, ContinuousOn j (closure (ball 0 R \ tubeRegion)) ∧
      MapsTo j (closure (ball 0 R \ tubeRegion)) (closure (F ⁻¹' (ball 0 R \ tubeRegion))) ∧
      ∀ x ∈ frontier (F ⁻¹' (ball 0 R \ tubeRegion)), j (F x) = x := by
  classical
  rintro ⟨j,hj,hjm,hjb⟩
  have hiso := (horizontal_isometry 0).continuous
  have hrim : ∀ v : Space 2, ‖v‖ = 3/4 → j (horizontal 0 v) = g (horizontal 0 v) := by
    intro v hv
    have ht : horizontal 0 v ∈ tubeRegion := annulus_in_tube hv.ge (by rw [hv]; norm_num)
    have h := hjb _ (inverse_in_frontier hinv hcov ht
      (closed_disc_in_closure hR (mem_closedBall_zero_iff.mpr hv.le)))
    rwa [hinv.1 _ ht] at h
  let σ : Space 2 → Space 3 := fun v =>
    if ‖v‖ ≤ 3/4 then j (horizontal 0 v) else g (horizontal 0 v)
  have hin : ∀ v : Space 2, ‖v‖ ≤ 3/4 → σ v = j (horizontal 0 v) := fun v hv => ite_eq_left hv
  have hannulus : ∀ v : Space 2, 3/4 ≤ ‖v‖ → σ v = g (horizontal 0 v) := by
    intro v hv
    by_cases h : ‖v‖ ≤ 3/4
    · rw [hin v h, hrim v (le_antisymm h hv)]
    · exact ite_eq_right h
  refine hloop 0 (33/40) ⟨⟨by norm_num,by norm_num⟩,by norm_num,by norm_num⟩ ⟨σ,?_,?_,?_⟩
  · have h1 : ContinuousOn σ (closedBall 0 (3/4)) :=
      (hj.comp hiso.continuousOn (closed_disc_in_closure hR)).congr
        fun v hv => hin v (mem_closedBall_zero_iff.mp hv)
    have hmaps : MapsTo (horizontal 0) {v | 3/4 ≤ ‖v‖ ∧ ‖v‖ ≤ 33/40} tubeRegion :=
      fun _ hv => annulus_in_tube hv.1 hv.2
    have h2 : ContinuousOn σ {v | 3/4 ≤ ‖v‖ ∧ ‖v‖ ≤ 33/40} :=
      (hg.comp hiso.continuousOn hmaps).congr fun v hv => hannulus v hv.1
    have hc : IsClosed {v : Space 2 | 3/4 ≤ ‖v‖ ∧ ‖v‖ ≤ 33/40} :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    refine (h1.union_of_isClosed h2 isClosed_closedBall hc).mono fun v hv => ?_
    rcases le_total ‖v‖ (3/4) with h | h
    · exact Or.inl (mem_closedBall_zero_iff.mpr h)
    · exact Or.inr ⟨h,mem_closedBall_zero_iff.mp hv⟩
  · rintro v hv ⟨c,hc,hcv⟩
    have hcF : F (σ v) = c := by rw [← hcv, hinv.1 c (core_inside_tube hc)]
    have hzero : infDist (F (σ v)) coreCircle = 0 := by rw [hcF, infDist_zero_of_mem hc]
    rcases le_total ‖v‖ (3/4) with h | h
    · have hmem : F (σ v) ∈ closure (ball 0 R \ tubeRegion) := by
        rw [hin v h]
        exact (mapsTo_preimage F _).closure hF
          (hjm (closed_disc_in_closure hR (mem_closedBall_zero_iff.mpr h)))
      have hfar : 1/4 ≤ infDist (F (σ v)) coreCircle := closure_off_tube _ hmem
      linarith
    · have hv' := mem_closedBall_zero_iff.mp hv
      rw [hannulus v h, hinv.1 _ (annulus_in_tube h hv'), infDist_horizontal_zero] at hzero
      linarith [abs_eq_zero.mp hzero]
  · intro v hv
    have hv' : ‖v‖ = 33/40 := mem_sphere_zero_iff_norm.mp hv
    exact hannulus v (by rw [hv']; norm_num)

/-- If the closure of the preimage is compact, then its image covers the closure of the target. -/
theorem closure_covered {V : Set (Space 3)} (hF : Continuous F) (honto : Function.Surjective F)
    (hc : IsCompact (closure (F ⁻¹' V))) : closure V ⊆ F '' closure (F ⁻¹' V) := by
  refine closure_minimal (fun z hz => ?_) (hc.image hF).isClosed
  obtain ⟨x,rfl⟩ := honto z
  exact ⟨x,subset_closure hz,rfl⟩

/-- **Remark 7.1**, the assertion on the boundary values, for functions on the whole space. No
continuous map `h` with a continuous inverse `j` carries the closed body onto the closed target
and agrees with `F` on the frontier of the body. -/
theorem no_homeomorphic_extension (hF : Continuous F) (honto : Function.Surjective F)
    (hinv : tubeInverse F g) (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hR : 3 < R) {U V : Set (Space 3)} (hV : V = ball 0 R \ tubeRegion) (hU : U = F ⁻¹' V) :
    ¬ ∃ h j : Space 3 → Space 3, ContinuousOn h (closure U) ∧ ContinuousOn j (closure V) ∧
      MapsTo h (closure U) (closure V) ∧ MapsTo j (closure V) (closure U) ∧
      LeftInvOn j h (closure U) ∧ RightInvOn j h (closure V) ∧ EqOn F h (frontier U) := by
  subst hV hU
  rintro ⟨h,j,-,hj,hm,hjm,hl,-,hb⟩
  have himg : j '' closure (ball 0 R \ tubeRegion) = closure (F ⁻¹' (ball 0 R \ tubeRegion)) :=
    subset_antisymm hjm.image_subset fun x hx => ⟨h x,hm hx,hl hx⟩
  have hball : IsCompact (closure (ball (0 : Space 3) R \ tubeRegion)) :=
    (isBounded_ball.subset sdiff_subset).isCompact_closure
  have hc := hball.image_of_continuousOn hj
  rw [himg] at hc
  refine no_boundary_inverse hF hinv hg hloop hR (closure_covered hF honto hc) ⟨j,hj,hjm,?_⟩
  intro x hx
  rw [hb hx]
  exact hl (frontier_subset_closure hx)

/-- **Remark 7.1**, the assertion on the boundary values. No homeomorphism of the closed body onto
the closed target agrees with `F` on the frontier of the body. -/
theorem no_homeomorph_extension (hF : Continuous F) (honto : Function.Surjective F)
    (hinv : tubeInverse F g) (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hR : 3 < R) {U V : Set (Space 3)} (hV : V = ball 0 R \ tubeRegion) (hU : U = F ⁻¹' V) :
    ¬ ∃ φ : closure U ≃ₜ closure V, ∀ x : closure U, (x : Space 3) ∈ frontier U →
      (φ x : Space 3) = F x := by
  classical
  rintro ⟨φ,hφ⟩
  let h : Space 3 → Space 3 := fun x => if hx : x ∈ closure U then φ ⟨x,hx⟩ else 0
  let j : Space 3 → Space 3 := fun z => if hz : z ∈ closure V then φ.symm ⟨z,hz⟩ else 0
  have hh : ∀ x (hx : x ∈ closure U), h x = φ ⟨x,hx⟩ := fun x hx => dite_eq_left hx
  have hj : ∀ z (hz : z ∈ closure V), j z = φ.symm ⟨z,hz⟩ := fun z hz => dite_eq_left hz
  refine no_homeomorphic_extension hF honto hinv hg hloop hR hV hU
    ⟨h,j,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp φ.continuous).congr fun x => (hh x x.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp φ.symm.continuous).congr fun z => (hj z z.2).symm
  · intro x hx
    rw [hh x hx]
    exact (φ ⟨x,hx⟩).2
  · intro z hz
    rw [hj z hz]
    exact (φ.symm ⟨z,hz⟩).2
  · intro x hx
    rw [hh x hx, hj _ (φ ⟨x,hx⟩).2]
    exact congrArg Subtype.val (φ.symm_apply_apply ⟨x,hx⟩)
  · intro z hz
    rw [hj z hz, hh _ (φ.symm ⟨z,hz⟩).2]
    exact congrArg Subtype.val (φ.apply_symm_apply ⟨z,hz⟩)
  · intro x hx
    have hx' := frontier_subset_closure hx
    rw [hh x hx']
    exact (hφ ⟨x,hx'⟩ hx).symm

/-- The same assertion for a continuous bijection of the closed body onto the closed target. If
`F` is proper, then the closed body is compact and the inverse is continuous. -/
theorem no_injective_extension (hF : IsProperMap F) (honto : Function.Surjective F)
    (hinv : tubeInverse F g) (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hR : 3 < R) {U V : Set (Space 3)} (hV : V = ball 0 R \ tubeRegion) (hU : U = F ⁻¹' V) :
    ¬ ∃ h : Space 3 → Space 3, ContinuousOn h (closure U) ∧ InjOn h (closure U) ∧
      h '' closure U = closure V ∧ EqOn F h (frontier U) := by
  rintro ⟨h,hh,hi,himg,hb⟩
  have hUc : IsCompact (closure U) := by
    refine (hF.isCompact_preimage (isCompact_closedBall (0 : Space 3) R)).closure_of_subset ?_
    rw [hU, hV]
    exact preimage_mono (sdiff_subset.trans ball_subset_closedBall)
  have : CompactSpace (closure U) := isCompact_iff_compactSpace.mp hUc
  have hbij : BijOn h (closure U) (closure V) := ⟨mapsTo_iff_image_subset.mpr himg.le,hi,himg.ge⟩
  have hc : Continuous (hbij.equiv h) := by
    refine Continuous.subtype_mk ?_ _
    exact continuousOn_iff_continuous_domRestrict.mp hh
  exact no_homeomorph_extension hF.continuous honto hinv hg hloop hR hV hU
    ⟨hc.homeoOfEquivCompactToT2,fun x hx => (hb hx).symm⟩

/-- The assertion for the reference map of the construction. The degree formula gives that the map
is onto. -/
theorem no_gap_boundary_values (degree : Published.degreeSpace) (hp : 3 < p) {Y₀ : Field 3}
    (h₀ : globalField p Y₀) (hfix : ∀ x ∉ closedBall (0 : Space 3) R, Y₀.val x = x)
    (hinv : tubeInverse Y₀.val g) (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hR : 3 < R) {U V : Set (Space 3)} (hV : V = ball 0 R \ tubeRegion) (hU : U = Y₀.val ⁻¹' V) :
    (¬ ∃ φ : closure U ≃ₜ closure V, ∀ x : closure U, (x : Space 3) ∈ frontier U →
      (φ x : Space 3) = Y₀.val x) ∧
    ¬ ∃ h : Space 3 → Space 3, ContinuousOn h (closure U) ∧ InjOn h (closure U) ∧
      h '' closure U = closure V ∧ EqOn Y₀.val h (frontier U) := by
  have hQ : IsCompact (closedBall (0 : Space 3) R) := isCompact_closedBall _ _
  have hprop := proper_of_eq_outside h₀.1 hQ.isBounded hfix
  have honto := onto_of_volume_formula hprop (degree p hp Y₀ h₀ _ hQ hfix).1
  exact ⟨no_homeomorph_extension h₀.1 honto hinv hg hloop hR hV hU,
    no_injective_extension hprop honto hinv hg hloop hR hV hU⟩

end Elastic
