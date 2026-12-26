-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Gluing
public import Elastic.Removable

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### The body without a gap

Remark 7.1. The body is the preimage of a ball without the closed tube around the unit circle.
There is no gap in the tube, so the extended competitor has the prescribed inverse on the whole
of each longitude, and the selection of short arcs is not needed. -/

variable {p q s R : ℝ} {W : Density 3} {U Q : Set (Space 3)} {Y₀ y : Field 3}
  {F F₀ g : Space 3 → Space 3}

/-- The body of the remark is the ball without the preimage of the closed tube. -/
theorem no_gap_body (hfix : ∀ x ∉ ball (0 : Space 3) R, F₀ x = x)
    (hi : InjOn F₀ (F₀ ⁻¹' (ball 0 R \ tubeRegion))ᶜ) :
    F₀ ⁻¹' (ball 0 R \ tubeRegion) = ball 0 R \ F₀ ⁻¹' tubeRegion := by
  ext x
  constructor
  · rintro ⟨hb,ht⟩
    refine ⟨by_contra fun hn => ?_,ht⟩
    rw [hfix x hn] at hb
    exact hn hb
  · rintro ⟨hb,ht⟩
    refine ⟨by_contra fun hn => ?_,ht⟩
    have hz := hfix (F₀ x) hn
    have hx : x = F₀ x := hi (fun h => hn h.1)
      (fun h => hn (by rw [← hz]; exact h.1)) hz.symm
    exact hn (by rw [← hx]; exact hb)

/-- The closure of a set without the tube has distance at least `1/4` from the unit circle. -/
theorem closure_off_tube (B : Set (Space 3)) :
    closure (B \ tubeRegion) ⊆ {z | 1/4 ≤ infDist z coreCircle} := by
  refine closure_minimal (fun z hz => ?_)
    (isClosed_le continuous_const (continuous_infDist_pt _))
  exact (not_le.mp (show ¬ infDist z coreCircle ≤ 1/4 from hz.2)).le

/-- In the interior of the tube each preimage under the extension is the prescribed one. -/
theorem inverse_in_tube {V : Set (Space 3)} (hout : EqOn F F₀ Uᶜ) (hinv : tubeInverse F₀ g)
    (himg : MapsTo F U (closure (V \ tubeRegion))) {x : Space 3}
    (hx : infDist (F x) coreCircle < 1/4) : x = g (F x) := by
  have hxU : x ∉ U := fun hu => absurd hx (not_lt.mpr (closure_off_tube V (himg hu)))
  have ht : F₀ x ∈ tubeRegion := by
    rw [← hout hxU]
    exact hx.le
  rw [hout hxU]
  exact (hinv.2 x ht).symm

/-- The extension takes the prescribed values on the whole preimage of the unit circle. -/
theorem core_value {V : Set (Space 3)} (hU : U = F₀ ⁻¹' (V \ tubeRegion))
    (hout : EqOn F F₀ Uᶜ) (hinv : tubeInverse F₀ g) {c : Space 3} (hc : c ∈ coreCircle) :
    F (g c) = c := by
  have hval := hinv.1 c (core_inside_tube hc)
  have hn : g c ∉ U := by
    rw [hU, mem_preimage, hval]
    exact fun h => h.2 (core_inside_tube hc)
  exact (hout hn).trans hval

/-- Step 6 of Proposition 6.3 without a gap. The lift of the entire boundary circle is the
prescribed longitude. -/
theorem no_gap_obstruction {t r δ η κ : ℝ} (hbox : (t,r) ∈ box)
    (hδ : 0 < δ) (hδκ : 12*δ ≤ κ) (hη : η ≤ 1/20)
    (hpre : ∀ x, infDist (F x) coreCircle < 1/4 → x = g (F x))
    (hcore : ∀ c ∈ coreCircle, F (g c) = c) (hgQ : MapsTo g coreCircle Q)
    (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hgmod : ∀ x ∈ tubeRegion, ∀ w ∈ tubeRegion, dist x w ≤ 2*η → dist (g x) (g w) ≤ δ)
    (hmod : ∀ x ∈ Q, ∀ w ∈ Q, dist x w < κ → dist (F x) (F w) < 3/20)
    (hfix : ∀ x ∉ Q, F x = x) (hd : discsInside Q) (honto : Function.Surjective F) :
    obstructed F Q (g '' coreCircle) δ η t := by
  have hr : 0 < r := lt_trans (by norm_num : (0:ℝ) < 4/5) hbox.2.1
  have hcyl : ∀ v ∈ sphere (0:Space 2) r, cyl 0 (horizontal t v) = (t,r) := by
    intro v hv
    rw [horizontal_cyl, mem_sphere_zero_iff_norm.mp hv]
  have hnear : ∀ v ∈ sphere (0:Space 2) r, infDist (horizontal t v) coreCircle ≤ 21/100 :=
    fun v hv => (infDist_circle_mem (hcyl v hv) (abs_le.mpr ⟨hbox.1.1.le,hbox.1.2.le⟩)
      ⟨hbox.2.1.le,hbox.2.2.le⟩).2
  have htube : ∀ v ∈ sphere (0:Space 2) r, horizontal t v ∈ tubeRegion :=
    fun v hv => (hnear v hv).trans (by norm_num)
  have hmem : ∀ v ∈ closedBall (0:Space 2) r, ∀ x, F x = horizontal t v → x ∈ Q := by
    intro v hv x hx
    by_contra hn
    rw [hfix x hn] at hx
    exact hn (hx.symm ▸ hd t r hbox v hv)
  refine ⟨r,hbox,hr,by linarith [hbox.2.1],fun v _ => honto _,fun v hv x hx =>
    ⟨hmem v hv x hx,?_⟩,g ∘ horizontal t,
    hg.comp (horizontal_isometry t).continuous.continuousOn htube,?_,?_,hloop t r hbox⟩
  · rintro _ ⟨c,hc,rfl⟩
    refine hδκ.trans (le_of_not_gt fun hlt => ?_)
    have hlt' := hmod x (hmem v hv x hx) (g c) (hgQ hc) hlt
    rw [hx, hcore c hc] at hlt'
    have hrad : (cyl 0 (horizontal t v)).2 ≤ 17/20 := by
      rw [horizontal_cyl]
      exact (mem_closedBall_zero_iff.mp hv).trans hbox.2.2.le
    exact hlt'.not_ge ((disc_far_from_core hrad).trans (infDist_le_dist_of_mem hc))
  · intro v hv x hx
    have hxg := hpre x (by rw [hx]; exact (hnear v hv).trans_lt (by norm_num))
    rw [hx] at hxg
    rw [hxg]
    exact (dist_self _).trans_le hδ.le
  · intro v hv u hu hdist
    refine hgmod _ (htube v hv) _ (htube u hu) ?_
    rw [(horizontal_isometry t).dist_eq, dist_comm]
    exact hdist

/-- The noninjectivity and whole-circle length consequences of Proposition 6.3
for one extended competitor. The separation modulus comes
from uniform continuity of the given map, and each height in the band is obstructed. -/
theorem no_gap_pinch {V : Set (Space 3)} (hQ : IsCompact Q) (ho : IsOpen U)
    (hU : U = F₀ ⁻¹' (V \ tubeRegion)) (hc : Continuous F) (hey : EqOn F y.val U)
    (hout : EqOn F F₀ Uᶜ) (hi : InjOn F Uᶜ) (himg : MapsTo F U (closure (V \ tubeRegion)))
    (hfix : ∀ x ∉ Q, F x = x) (honto : Function.Surjective F)
    (hconn : ∀ S, IsCompact S → IsConnected S → IsConnected (F ⁻¹' S))
    (hd : discsInside Q) (hinv : tubeInverse F₀ g) (hgQ : MapsTo g coreCircle Q)
    (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g) : pinch U y := by
  obtain ⟨κ,hκ,hmod⟩ := uniformContinuousOn_iff.mp
    (hQ.uniformContinuousOn_of_continuous hc.continuousOn) (3/20) (by norm_num)
  have hδ : 0 < κ/12 := by positivity
  obtain ⟨a,ha,hgmod⟩ := uniformContinuousOn_iff.mp
    (tube_compact.uniformContinuousOn_of_continuous hg) (κ/12) hδ
  have hη : 0 < min (1/20) (a/4) := lt_min (by norm_num) (by positivity)
  have hη' : min (1/20) (a/4) ≤ a/4 := min_le_right _ _
  have hT : 0 < volume (Ioo (-(1/16)) (1/16) : Set ℝ) := by
    rw [Real.volume_Ioo]
    norm_num
  refine (pinch_of_discs hQ ho hc hey hi hconn (H := g '' coreCircle) hδ hη
    measurableSet_Ioo hT ?_).1
  intro t ht
  exact no_gap_obstruction (r := 33/40) (κ := κ) ⟨ht,by norm_num,by norm_num⟩ hδ (by linarith)
    (min_le_left _ _) (fun _ hx => inverse_in_tube hout hinv himg hx)
    (fun _ hx => core_value hU hout hinv hx) hgQ hg hloop
    (fun x hx w hw hdist => (hgmod x hx w hw (by linarith)).le) hmod hfix hd honto

/-- Pasting a competitor into the reference field on a bounded open set. -/
theorem global_paste_open (hp : 3 < p) (h₀ : globalField p Y₀) (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hw : W1 W) (hy : admissible U Y₀.val W y)
    (hE : gradientEnergy U p y < ∞) : globalField p (paste U y Y₀) := by
  refine ⟨paste_continuous hy h₀.1 (eqOn_refl _ _),
    gradient_pasting p hp Y₀ h₀ U ho hb (h₀.sobolev_bounded hp hb) y hy.1 hy.2.2.1 hy.2.1,
    paste_meas ho hy.2.2.1 h₀,?_,paste_positive ho hw hy h₀.2.2.2.2⟩
  intro K hK
  exact (lintegral_mono_set (show K ⊆ K ∪ closure U from subset_union_left)).trans_lt
    ((paste_gradientEnergy ho (subset_closure.trans subset_union_right)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hE,h₀.2.2.2.1 _ (hK.union hb.isCompact_closure)⟩))

/-- Circle estimates and a pinch for every deformation of finite energy with the reference
boundary values, for a body without a gap. -/
theorem no_gap_estimates (degree : Published.degreeSpace) (coarea : Published.coareaSpace)
    (hp : 3 < p) (hw : W1 W) (hg : W2 W p q s) (h₀ : globalField p Y₀)
    (hfix : ∀ x ∉ closedBall (0 : Space 3) R, Y₀.val x = x)
    (hd : discsInside (closedBall 0 R)) (hinv : tubeInverse Y₀.val g)
    (hgc : ContinuousOn g tubeRegion) (hgQ : MapsTo g coreCircle (closedBall 0 R))
    (hloop : longitudeCondition g) (hU : U = Y₀.val ⁻¹' (ball 0 R \ tubeRegion))
    (hi : InjOn Y₀.val Uᶜ) (hy : admissible U Y₀.val W y) :
    IsOpen U ∧ Bornology.IsBounded U ∧ regularCircles U y ∧ pinch U y := by
  have hQ : IsCompact (closedBall (0 : Space 3) R) := isCompact_closedBall _ _
  have ho : IsOpen U := by
    rw [hU]
    exact (isOpen_ball.sdiff tube_compact.isClosed).preimage h₀.1
  have hUQ : U ⊆ closedBall 0 R := by
    intro x hx
    by_contra hn
    rw [hU, mem_preimage, hfix x hn] at hx
    exact hn (ball_subset_closedBall hx.1)
  have hb : Bornology.IsBounded U := hQ.isBounded.subset hUQ
  have hE : gradientEnergy U p y < ∞ :=
    finite_growth hg hw hb.measure_lt_top hy (F := fun A => ‖A‖ ^ p) (fun _ hdet =>
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hY := global_paste_open hp h₀ ho hb hw hy hE
  have hfix' := paste_fixed (y := y) hUQ hfix
  obtain ⟨hvol,hloc⟩ := degree p hp _ hY _ hQ hfix'
  have hvol₀ := (degree p hp Y₀ h₀ _ hQ hfix).1
  have hj := hY.jacMeas
  have hpos := hY.2.2.2.2
  have hout := paste_outside U y Y₀
  have hin := paste_inside U y Y₀
  exact ⟨ho,hb,circle_estimates hw hy hvol hin
      (cylinder_coarea coarea hp hw hg ho hb.measure_lt_top hy),
    no_gap_pinch hQ ho hU hY.1 hin.1.symm hout.1 (paste_inj_exterior hi)
      (extension_image ho hU hY.1 h₀.1 hout hvol hvol₀ hj hpos) hfix'
      (onto_of_volume_formula (proper_of_eq_outside hY.1 hQ.isBounded hfix') hvol)
      (extension_connected hY.1 hQ hfix' hvol hj hpos hloc) hd hinv hgQ hgc hloop⟩

/-- **Remark 7.1**, the assertion on the stress. For the body without a gap the stress of every
deformation of finite energy with the reference boundary values fails to be locally integrable.
There is no bound on the energy and no comparison with the minimum. -/
theorem no_gap_stress (degree : Published.degreeSpace) (coarea : Published.coareaSpace)
    (hp : 3 < p) (hq : 2 < q) (hs : 1/(q-2) ≤ s)
    (hw : W1 W) (hg : W2 W p q s) (hder : W3 W s) (h₀ : globalField p Y₀)
    (hfix : ∀ x ∉ closedBall (0 : Space 3) R, Y₀.val x = x)
    (hd : discsInside (closedBall 0 R)) (hinv : tubeInverse Y₀.val g)
    (hgc : ContinuousOn g tubeRegion) (hgQ : MapsTo g coreCircle (closedBall 0 R))
    (hloop : longitudeCondition g) (hU : U = Y₀.val ⁻¹' (ball 0 R \ tubeRegion))
    (hi : InjOn Y₀.val Uᶜ) :
    ∀ y : Field 3, admissible U Y₀.val W y →
      ¬ locallyL1 U (fun x => stress W (y.grad x)) := by
  intro y hy
  obtain ⟨_,hb,hreg,hpinch⟩ :=
    no_gap_estimates degree coarea hp hw hg h₀ hfix hd hinv hgc hgQ hloop hU hi hy
  exact (stress_of_pinch hb.measure_lt_top hy hq hs hw hg hder hreg hpinch).1

end Elastic
