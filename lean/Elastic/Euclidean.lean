-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Frame
public import Elastic.TransferLongitude

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open Trefoil (threeSphere)
open SphereCoords (Pair)

/-- Source and target sphere coordinates chosen so that the collapse is
the identity at infinity in the corresponding Euclidean coordinates. -/
structure Model (b : ℝ) where
  E : Exterior b
  J : Interpolation
  T : TargetFrame
  S : SphereChange
  pole : E.collapse J S.pole = T.D.pole
  far : ∀ᶠ z in cocompact (Space 3), E.collapse J (S.incl z) = T.D.incl z

namespace Model
variable {b : ℝ}

theorem exists_model (pal : Published.palais) (hb : 0 < b) (hb' : b < 1) :
    Nonempty (Model b) := by
  obtain ⟨E⟩ := Equianharmonic.exterior_exists hb hb'
  obtain ⟨J⟩ := Exterior.interpolation_exists
  obtain ⟨T⟩ := TargetFrame.exists_frame
  obtain ⟨x,hx,he⟩ := E.onto_sphere J T.D.pole_mem
  obtain ⟨D,hD⟩ := E.local_change J pal hx (by rw [he]; exact T.pole_ne)
  let S := D.symm.comp T.D
  have hDx : D.f x = T.D.pole := (hD.eq_of_nhdsWithin hx).trans he
  have hs : S.pole = x := (congrArg D.g hDx.symm).trans (D.left hx)
  refine ⟨⟨E,J,T,S,hs ▸ he,?_⟩⟩
  have ht := S.incl_cocompact
  rw [hs] at ht
  filter_upwards [ht.eventually hD] with z hz
  exact hz.symm.trans (D.right (T.D.incl_mem z))

variable (M : Model b)

def F := M.E.collapse M.J
def Y (x : Space 3) := M.T.D.proj (M.F (M.S.incl x))
def g (z : Space 3) := M.S.proj (M.E.pick M.J (M.T.D.incl z))
def Z := {x : Space 3 | (M.F (M.S.incl x)).1 = 0}

theorem F_mem {x : Pair} (hx : x ∈ threeSphere) : M.F x ∈ threeSphere :=
  M.E.collapse_mem M.J hx

theorem F_cont : ContinuousOn M.F threeSphere := M.E.collapse_cont M.J

theorem continuous_comp : Continuous (M.F ∘ M.S.incl) :=
  M.F_cont.comp_continuous M.S.incl_smooth.continuous M.S.incl_mem

theorem F_ne {x : Pair} (hx : x ∈ threeSphere) (hn : x ≠ M.S.pole) :
    M.F x ≠ M.T.D.pole := by
  intro he
  exact hn (M.E.collapse_injective M.J hx M.S.pole_mem
    (by change (M.F x).1 ≠ 0; rw [he]; exact M.T.pole_ne) (he.trans M.pole.symm))

theorem F_incl_ne (x : Space 3) : M.F (M.S.incl x) ≠ M.T.D.pole :=
  M.F_ne (M.S.incl_mem x) (M.S.incl_ne x)

theorem incl_Y (x : Space 3) : M.T.D.incl (M.Y x) = M.F (M.S.incl x) :=
  M.T.D.incl_proj (M.F_mem (M.S.incl_mem x)) (M.F_incl_ne x)

theorem continuous : Continuous M.Y := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (M.T.D.proj_smooth (M.F_mem (M.S.incl_mem x)) (M.F_incl_ne x)).continuousAt.comp
    (f := M.F ∘ M.S.incl) M.continuous_comp.continuousAt

theorem fixed : M.Y =ᶠ[cocompact (Space 3)] id := by
  filter_upwards [M.far] with z hz
  exact (congrArg M.T.D.proj hz).trans (M.T.D.proj_incl z)

theorem pick_ne {y : Pair} (hy : y ∈ threeSphere) (hn : y ≠ M.T.D.pole) :
    M.E.pick M.J y ≠ M.S.pole := by
  intro e
  have eq := (M.E.pick_spec M.J hy).2
  rw [e,M.pole] at eq
  exact hn eq.symm

theorem incl_g (z : Space 3) : M.S.incl (M.g z) = M.E.pick M.J (M.T.D.incl z) :=
  M.S.incl_proj (M.E.pick_spec M.J (M.T.D.incl_mem z)).1
    (M.pick_ne (M.T.D.incl_mem z) (M.T.D.incl_ne z))

theorem Y_g (z : Space 3) : M.Y (M.g z) = z := by
  apply M.T.D.incl_inj
  rw [M.incl_Y,M.incl_g]
  exact (M.E.pick_spec M.J (M.T.D.incl_mem z)).2

theorem g_Y {x : Space 3} (hx : x ∉ M.Z) : M.g (M.Y x) = x := by
  apply M.S.incl_inj
  rw [M.incl_g,M.incl_Y]
  exact M.E.pick_eq M.J (M.S.incl_mem x) hx rfl

theorem injOn : InjOn M.Y M.Zᶜ := by
  intro x hx y hy e
  exact (M.g_Y hx).symm.trans ((congrArg M.g e).trans (M.g_Y hy))

theorem Z_closed : IsClosed M.Z := isClosed_eq M.continuous_comp.fst continuous_const

theorem Y_coordinates {x : Space 3} (hx : x ∉ M.Z) : CoordinatesAt M.Y x := by
  have hF := M.E.regular M.J (M.S.incl_mem x) hx
  have h := hF.comp (M.S.incl_coordinates x) (Eventually.of_forall M.S.incl_mem)
  exact M.T.D.proj_coordinates h (Eventually.of_forall fun y => M.F_mem (M.S.incl_mem y))
    (M.F_incl_ne x)

theorem tube_inv : tubeInverse M.Y M.g := by
  refine ⟨fun z _ => M.Y_g z,fun x hx => M.g_Y ?_⟩
  change (M.F (M.S.incl x)).1 ≠ 0
  rw [← M.incl_Y]
  exact M.T.incl_first hx

theorem g_tube {z : Space 3} (hz : z ∈ tubeRegion) :
    M.S.incl (M.g z) = M.E.unroll (Stereo.lift3 z) := by
  rw [M.incl_g,M.T.incl_fixed hz]
  have hm := Stereo.lift3_mem z
  have hn := Stereo.fst_lift3_ne_zero hz
  have hr : SphereCoords.ratio (Stereo.lift3 z) ≤ 1 :=
    (Stereo.ratio_lift3_le hz).trans (by norm_num)
  exact M.E.pick_eq M.J (M.E.unroll_spec hn hr).1.1 hn (M.E.collapse_unroll M.J hm hn hr)

theorem g_cont : ContinuousOn M.g tubeRegion := by
  intro z hz
  have hn := Stereo.fst_lift3_ne_zero hz
  have hr : SphereCoords.ratio (Stereo.lift3 z) ≤ 1 :=
    (Stereo.ratio_lift3_le hz).trans (by norm_num)
  have hs := M.S.proj_smooth (M.S.incl_mem (M.g z)) (M.S.incl_ne (M.g z))
  rw [M.g_tube hz] at hs
  have hc : ContinuousAt (M.S.proj ∘ (M.E.unroll ∘ Stereo.lift3)) z :=
    hs.continuousAt.comp (f := M.E.unroll ∘ Stereo.lift3)
      ((M.E.unroll_smooth hn hr).continuousAt.comp (f := Stereo.lift3) Stereo.contDiff_lift3.continuous.continuousAt)
  exact hc.continuousWithinAt.congr (fun y hy => by simp [← M.g_tube hy,M.S.proj_incl])
    (by simp [← M.g_tube hz,M.S.proj_incl])

theorem knot_eq : M.S.incl ⁻¹' Trefoil.knot = M.g '' coreCircle := by
  ext x
  constructor
  · intro hx
    have h2 := (M.E.knot_iff M.J (M.S.incl_mem x)).mpr hx
    have hc : M.Y x ∈ coreCircle := by
      have he := (M.incl_Y x).symm
      have he' : (M.T.D.incl (M.Y x)).2 = 0 := by rw [← he]; exact h2
      apply Stereo.snd_lift3_eq_zero.mp
      have e : M.T.D.f (M.T.D.incl (M.Y x)) = M.T.D.incl (M.Y x) :=
        M.T.fixed _ (M.T.D.incl_mem _) (by rw [he',norm_zero]; exact norm_nonneg _)
      have h' := M.T.D.inj (M.T.D.incl_mem (M.Y x)) (Stereo.lift3_mem (M.Y x)) e
      rw [← h']
      exact he'
    exact ⟨_,hc,M.tube_inv.2 x (core_inside_tube hc)⟩
  · rintro ⟨z,hz,rfl⟩
    apply (M.E.knot_iff M.J (M.S.incl_mem _)).mp
    change (M.F (M.S.incl (M.g z))).2 = 0
    rw [← M.incl_Y,M.Y_g,M.T.incl_fixed (core_inside_tube hz)]
    exact Stereo.snd_lift3_of_core hz

theorem longitude_closed : closedLongitude M.g := by
  apply longitude_transfer M.S.incl_smooth.continuous M.S.incl_mem M.knot_eq
  intro t r h
  let w : ℂ := (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I
  have hw : w ≠ 0 := Stereo.normalValue_ne h
  have hchart (a : Circle) : Stereo.circlePoint t r a ∈ tubeRegion := by
    exact (infDist_circle_mem (Stereo.cyl_circlePoint (Stereo.box_pos h).le t (Circle.norm_coe a))
      (abs_le.mpr h.1) h.2).2.trans (by norm_num)
  have hval (a : Circle) :
      Trefoil.phase (M.S.incl (M.g (Stereo.circlePoint t r a))) = a ∧
      Trefoil.poly (M.S.incl (M.g (Stereo.circlePoint t r a))) = (M.E.ε:ℂ)*w := by
    have hp := hchart a
    obtain ⟨hd,hn,-⟩ := Stereo.horizontal_circle (z := Stereo.circlePoint t r a) h
      (Circle.norm_coe _) rfl
    obtain ⟨-,h₁,h₂⟩ := M.E.unroll_spec (Stereo.fst_lift3_ne_zero hp)
      ((Stereo.ratio_lift3_le hp).trans (by norm_num))
    rw [M.g_tube hp,h₁,h₂,hd,hn]
    exact ⟨rfl,rfl⟩
  have hl : ‖(M.E.ε:ℂ)*w‖ ≤ Trefoil.tubeRadius := by
    have hp := hchart 1
    have he := M.E.unroll_spec (Stereo.fst_lift3_ne_zero hp)
      ((Stereo.ratio_lift3_le hp).trans (by norm_num))
    rw [← (hval 1).2,M.g_tube hp]
    exact he.1.2.trans M.E.tube_size.le
  refine ⟨1,_,norm_one, norm_pos_iff.mpr (mul_ne_zero M.E.ε_ne hw),hl,fun a => ?_⟩
  rw [one_mul]
  exact ⟨M.S.incl_mem _,hval a⟩

theorem longitude : longitudeCondition M.g :=
  fun t r h => M.longitude_closed t r (box_sub_closedBand h)

end Model
end Elastic
