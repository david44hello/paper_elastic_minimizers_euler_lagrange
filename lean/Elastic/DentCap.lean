-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.DentChart
public import Elastic.DentAngles

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.DentChart
open SphereCoords (Pair dir normal)
open Trefoil (threeSphere)

namespace Shape
variable {T : TargetFrame} {e : ℝ} {c : Space 3 → ℝ × ℂ} (h : Shape T e c)
include h

theorem cap : Cap T (place ∘ c) := by
  have hu {x : Space 3} (hx : x ∈ closedBall 0 1) : |(c x).1| < Real.pi :=
    (h.upper x hx).trans_lt (sub_lt_self _ h.angle.1)
  refine ⟨⟨?_,?_⟩,h.contains (mem_of_mem_nhdsWithin T.D.pole_mem (central_mem T)),fun x _ => avoids _⟩
  · intro x hx y hy he
    change place (c x) = place (c y) at he
    apply h.inj
    exact Prod.ext (Stereo.injOn_cut (hu hx) (hu hy)
      ((place_dir _).symm.trans ((congrArg (fun z : Pair => dir z.1) he).trans (place_dir _))))
      ((place_normal _).symm.trans ((congrArg normal he).trans (place_normal _)))
  · exact fun _ _ => Eventually.of_forall fun z =>
      ⟨mem _,CoordinatesAt.comp (f := c) (x := z) (coordinates _) (h.coord z)⟩

theorem in_closed {z : Space 3} (hz : z ∈ tubeRegion) :
    T.D.incl z ∈ (place ∘ c) '' closedBall 0 1 ↔ e ≤ angleAbs z := by
  rw [T.incl_fixed hz,← Stereo.closed_cut hz h.angle]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨(c x).1,h.upper x hx,(place_dir (c x)).symm.trans
      (congrArg (fun y : Pair => dir y.1) he)⟩
  · rintro ⟨t,ht,he⟩
    have hw : ‖normal (Stereo.lift3 z)‖ ≤ width T/2 := by
      rw [SphereCoords.norm_normal]
      linarith [Stereo.ratio_lift3_le hz,width_gt T]
    obtain ⟨x,hx,hx'⟩ := (h.sides t _ hw).1.mpr ht
    refine ⟨x,hx,?_⟩
    rw [Function.comp_apply,hx']
    exact lift_point (Stereo.lift3_mem _) (Stereo.fst_lift3_ne_zero hz) he

theorem in_open {z : Space 3} (hz : z ∈ tubeRegion) :
    T.D.incl z ∈ (place ∘ c) '' ball 0 1 ↔ e < angleAbs z := by
  rw [T.incl_fixed hz,← Stereo.open_cut hz h.angle]
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨(c x).1,h.interior_angle hx,(place_dir (c x)).symm.trans
      (congrArg (fun y : Pair => dir y.1) he)⟩
  · rintro ⟨t,ht,he⟩
    have hw : ‖normal (Stereo.lift3 z)‖ ≤ width T/2 := by
      rw [SphereCoords.norm_normal]
      linarith [Stereo.ratio_lift3_le hz,width_gt T]
    obtain ⟨x,hx,hx'⟩ := (h.sides t _ hw).2.mpr ht
    refine ⟨x,hx,?_⟩
    rw [Function.comp_apply,hx']
    exact lift_point (Stereo.lift3_mem _) (Stereo.fst_lift3_ne_zero hz) he

theorem cut (pal : Published.palais) : cuts (leftover T.D (place ∘ c)) e := by
  have hc := (sphereCell.complement pal T.D h.cap.cell h.cap.inside).2
  constructor
  · intro z hz
    have ht := band_inside hz
    rw [hc]
    exact ⟨(h.in_closed ht).not.trans not_le,(h.in_open ht).not.trans not_lt⟩
  · intro z hz he
    exact fun hmem => hmem ((h.in_closed (core_inside_tube hz)).mpr he)

end Shape

theorem uniform_target (T : TargetFrame) :
    ∃ K : Set (Space 3), IsCompact K ∧
      ∀ e c, Shape T e c → leftover T.D (place ∘ c) ⊆ K := by
  have hm := T.D.incl_cocompact (central_mem T)
  obtain ⟨K,hK,he⟩ := mem_cocompact.mp hm
  refine ⟨K,hK,fun e c h z hz => ?_⟩
  exact by_contra fun hn => hz (image_mono ball_subset_closedBall (h.contains (he hn)))

end Elastic.DentChart
