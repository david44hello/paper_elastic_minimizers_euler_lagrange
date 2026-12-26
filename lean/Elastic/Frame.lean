-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Cell

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open Trefoil (threeSphere)
open SphereCoords (Pair)

namespace SphereChange
variable (D : SphereChange)

def pole := D.f Stereo.pole
def incl (z : Space 3) := D.f (Stereo.lift3 z)
def proj (x : Pair) := Stereo.proj3 (D.g x)

theorem pole_mem : D.pole ∈ threeSphere := D.maps Stereo.pole_mem
theorem incl_mem (z : Space 3) : D.incl z ∈ threeSphere := D.maps (Stereo.lift3_mem z)
theorem incl_ne (z : Space 3) : D.incl z ≠ D.pole :=
  fun h => Stereo.lift3_ne_pole z (D.inj (Stereo.lift3_mem z) Stereo.pole_mem h)

theorem proj_incl (z : Space 3) : D.proj (D.incl z) = z := by
  rw [proj,incl,D.left (Stereo.lift3_mem z),Stereo.proj3_lift3]

theorem inv_ne {x : Pair} (hx : x ∈ threeSphere) (hn : x ≠ D.pole) : D.g x ≠ Stereo.pole :=
  fun h => hn ((D.right hx).symm.trans (congrArg D.f h))

theorem incl_proj {x : Pair} (hx : x ∈ threeSphere) (hn : x ≠ D.pole) : D.incl (D.proj x) = x := by
  rw [incl,proj,Stereo.lift3_proj3 (D.back hx) (D.inv_ne hx hn),D.right hx]

theorem incl_inj : Function.Injective D.incl :=
  Function.LeftInverse.injective (show Function.LeftInverse D.proj D.incl from D.proj_incl)

theorem incl_smooth : ContDiff ℝ ∞ D.incl :=
  contDiff_iff_contDiffAt.mpr fun z =>
    (D.smooth _ (Stereo.lift3_mem z)).comp z Stereo.contDiff_lift3.contDiffAt

theorem proj_smooth {x : Pair} (hx : x ∈ threeSphere) (hn : x ≠ D.pole) :
    ContDiffAt ℝ ∞ D.proj x :=
  (Stereo.contDiffAt_proj3 (D.back hx) (D.inv_ne hx hn)).comp x (D.smoothInv x hx)

theorem incl_coordinates (z : Space 3) : CoordinatesAt D.incl z :=
  ⟨D.incl_smooth.contDiffAt,D.proj,D.proj_smooth (D.incl_mem z) (D.incl_ne z),
    Eventually.of_forall D.proj_incl⟩

theorem incl_tendsto (z : Space 3) :
    Tendsto D.incl (𝓝 z) (𝓝[threeSphere] (D.incl z)) :=
  tendsto_nhdsWithin_iff.mpr ⟨D.incl_smooth.continuous.tendsto _,Eventually.of_forall D.incl_mem⟩

theorem proj_coordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Pair} {x : E} (hf : CoordinatesAt f x)
    (h : ∀ᶠ y in 𝓝 x, f y ∈ threeSphere) (hn : f x ≠ D.pole) :
    CoordinatesAt (D.proj ∘ f) x := by
  refine hf.comp_of_left (D.proj_smooth h.self_of_nhds hn) D.incl_smooth.contDiffAt ?_
  filter_upwards [h,hf.1.continuousAt.eventually_ne hn] with z hz he
  exact D.incl_proj hz he

/-- The chart tends to its missing point as the Euclidean norm tends to infinity. -/
theorem incl_cocompact : Tendsto D.incl (cocompact (Space 3)) (𝓝[threeSphere] D.pole) := by
  intro U hu
  obtain ⟨V,ho,hp,hv⟩ := mem_nhdsWithin.mp hu
  have hk := Trefoil.isCompact_threeSphere.diff ho
  have hproj : ContinuousOn D.proj (threeSphere \ V) := fun x hx =>
    (D.proj_smooth hx.1 (fun e => hx.2 (e ▸ hp))).continuousAt.continuousWithinAt
  apply mem_cocompact.mpr
  refine ⟨_,hk.image_of_continuousOn hproj,fun z hz => hv ⟨?_, D.incl_mem z⟩⟩
  by_contra he
  exact hz ⟨D.incl z,⟨D.incl_mem z,he⟩,D.proj_incl z⟩

end SphereChange

/-- The shift moves the pole off the collapsed circle and fixes the target tube. -/
structure TargetFrame where
  D : SphereChange
  a : ℝ
  pos : 0 < a
  small : a < 1/2
  fixed : ∀ x ∈ threeSphere, ‖x.2‖ ≤ ‖x.1‖ → D.f x = x
  value : D.pole = SphereCoords.unit (-(a:ℂ),Complex.I)

namespace TargetFrame
open SphereCoords

theorem exists_frame : Nonempty TargetFrame := by
  obtain ⟨D,F,a,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := exists_pole_shift
  exact ⟨⟨⟨D,F,h₃,h₄,h₅,h₆,fun x hx => (h₇ x hx).1,fun x hx => (h₇ x hx).2⟩,a,h₁,h₂,h₈,h₉⟩⟩

variable (T : TargetFrame)

theorem pole_ne : T.D.pole.1 ≠ 0 := by
  rw [T.value]
  apply unit_fst_ne
  exact neg_ne_zero.mpr (by exact_mod_cast T.pos.ne')

theorem pole_dir : dir T.D.pole.1 = -1 := by
  have h : (-(T.a:ℂ),Complex.I) ≠ (0:Pair) := fun e => Complex.I_ne_zero (congrArg Prod.snd e)
  rw [T.value,dir_unit_fst h]
  simpa [dir] using dir_mul T.pos (-1)

theorem pole_normal : normal T.D.pole = Complex.I / (T.a:ℂ) := by
  have h : (-(T.a:ℂ),Complex.I) ≠ (0:Pair) := fun e => Complex.I_ne_zero (congrArg Prod.snd e)
  rw [T.value,normal_unit h]
  simp only [normal,norm_neg,Complex.norm_real,Real.norm_of_nonneg T.pos.le]

theorem incl_fixed {z : Space 3} (hz : z ∈ tubeRegion) : T.D.incl z = Stereo.lift3 z := by
  apply T.fixed _ (Stereo.lift3_mem _)
  have hp := norm_pos_iff.mpr (Stereo.fst_lift3_ne_zero hz)
  have he : ratio (Stereo.lift3 z) ≤ 1 := (Stereo.ratio_lift3_le hz).trans (by norm_num)
  exact (div_le_one hp).mp he

theorem incl_first {z : Space 3} (hz : z ∈ tubeRegion) : (T.D.incl z).1 ≠ 0 := by
  rw [T.incl_fixed hz]
  exact Stereo.fst_lift3_ne_zero hz

theorem incl_ratio {z : Space 3} (hz : z ∈ tubeRegion) : ratio (T.D.incl z) ≤ 1/2 := by
  rw [T.incl_fixed hz]
  exact Stereo.ratio_lift3_le hz

end TargetFrame
end Elastic
