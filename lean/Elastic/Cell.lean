-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Inputs.Palais
public import Elastic.RegularSphere
public import Elastic.PoleShift
public import Elastic.Ratio

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open Trefoil (threeSphere)
open SphereCoords (Pair)
open SphereAtlas
namespace SphereChange

def symm (D : SphereChange) : SphereChange :=
  ⟨D.g,D.f,D.back,D.maps,D.right,D.left,D.smoothInv,D.smooth⟩

def comp (D C : SphereChange) : SphereChange where
  f := D.f ∘ C.f
  g := C.g ∘ D.g
  maps := D.maps.comp C.maps
  back := C.back.comp D.back
  left x hx := by simp [D.left (C.maps hx),C.left hx]
  right x hx := by simp [C.right (D.back hx),D.right hx]
  smooth x hx := (D.smooth _ (C.maps hx)).comp x (C.smooth _ hx)
  smoothInv x hx := (C.smoothInv _ (D.back hx)).comp x (D.smoothInv _ hx)

theorem regular (D : SphereChange) {x : Pair} (hx : x ∈ threeSphere) : RegularAt D.f x :=
  ⟨D.f,D.g,D.smooth _ hx,D.smoothInv _ (D.maps hx),
    by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨rfl,D.left hy⟩⟩

theorem inj (D : SphereChange) : InjOn D.f threeSphere := D.left.injOn

theorem onto (D : SphereChange) : SurjOn D.f threeSphere threeSphere :=
  fun _ hy => ⟨_, D.back hy,D.right hy⟩

theorem cont (D : SphereChange) : ContinuousOn D.f threeSphere :=
  fun x hx => (D.smooth x hx).continuousAt.continuousWithinAt

theorem contInv (D : SphereChange) : ContinuousOn D.g threeSphere := D.symm.cont

end SphereChange

theorem coordinates_lift3 (z : Space 3) : CoordinatesAt Stereo.lift3 z :=
  ⟨Stereo.contDiff_lift3.contDiffAt,Stereo.proj3,
    Stereo.contDiffAt_proj3 (Stereo.lift3_mem z) (Stereo.lift3_ne_pole z),
    Eventually.of_forall Stereo.proj3_lift3⟩

theorem sphere_param {x : Pair} (hx : x ∈ threeSphere) :
    ∃ (φ : Space 3 → Pair) (a : Space 3), φ a = x ∧ Function.Injective φ ∧
      ∀ z, φ z ∈ threeSphere ∧ CoordinatesAt φ z := by
  have hi := Function.LeftInverse.injective
    (show Function.LeftInverse Stereo.proj3 Stereo.lift3 from Stereo.proj3_lift3)
  by_cases h : x = Stereo.pole
  · have hm : -x ∈ threeSphere := by simpa [Trefoil.threeSphere] using hx
    have hn : -x ≠ Stereo.pole := by
      rw [h]
      intro e
      have ht := congrArg (fun y : Pair => y.2.im) e
      norm_num [Stereo.pole] at ht
    refine ⟨fun z => -Stereo.lift3 z,Stereo.proj3 (-x),by simp only [Stereo.lift3_proj3 hm hn,neg_neg],
      fun _ _ e => hi (neg_injective e), fun z => ⟨?_,?_⟩⟩
    · simpa [Trefoil.threeSphere] using Stereo.lift3_mem z
    · exact (coordinates_lift3 z).comp_of_left (g := fun y => -y) (ψ := fun y => -y)
        contDiffAt_id.neg contDiffAt_id.neg (Eventually.of_forall fun _ => neg_neg _)
  exact ⟨Stereo.lift3,Stereo.proj3 x,Stereo.lift3_proj3 hx h,hi,
    fun z => ⟨Stereo.lift3_mem z,coordinates_lift3 z⟩⟩

/-- Local form of the ball extension theorem at a regular point, for a
sphere map that is injective above regular values. -/
theorem extend_near (pal : Published.palais) {F : Pair → Pair}
    (hm : MapsTo F threeSphere threeSphere) {x : Pair} (hx : x ∈ threeSphere)
    (hr : ∀ᶠ y in 𝓝[threeSphere] x, RegularAt F y ∧
      ∀ z ∈ threeSphere, F z = F y → z = y) :
    ∃ D : SphereChange, D.f =ᶠ[𝓝[threeSphere] x] F := by
  obtain ⟨φ,a,rfl,hi,hφ⟩ := sphere_param hx
  have hc : Continuous φ := continuous_iff_continuousAt.mpr fun z => (hφ z).2.1.continuousAt
  have ht : Tendsto φ (𝓝 a) (𝓝[threeSphere] (φ a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto a,Eventually.of_forall fun y => (hφ y).1⟩
  let P := fun y => RegularAt F (φ y) ∧ ∀ z ∈ threeSphere, F z = F (φ y) → z = φ y
  have hP : ∀ᶠ y in 𝓝 a, P y := ht.eventually hr
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hP.eventually_nhds
  have h₁ : sphereCell (closedBall a r) φ :=
    ⟨hi.injOn,fun _ _ => Eventually.of_forall hφ⟩
  have h₂ : sphereCell (closedBall a r) (F ∘ φ) := by
    constructor
    · intro u _ v hv e
      exact hi ((show ∀ᶠ z in 𝓝 v, P z from hsub hv).self_of_nhds.2 _ (hφ u).1 e)
    · intro u hu
      filter_upwards [show ∀ᶠ z in 𝓝 u, P z from hsub hu] with v hv
      exact ⟨hm (hφ v).1,hv.1.comp (hφ v).2 (Eventually.of_forall fun y => (hφ y).1)⟩
  obtain ⟨D,hD⟩ := pal _ _ hr φ _ h₁ h₂
  refine ⟨D,?_⟩
  filter_upwards [SphereAtlas.image_mem (hφ a).2 (by simp [Space])
    (Eventually.of_forall fun y => (hφ y).1) (closedBall_mem_nhds a hr)] with y hy
  obtain ⟨z,hz,rfl⟩ := hy
  exact hD hz

namespace Exterior
variable {b : ℝ} (E : Exterior b) (J : Interpolation)

theorem interpolation_exists : Nonempty Interpolation := by
  obtain ⟨L,h₁,h₂,h₃,h₄,h₅,h₆⟩ := exists_ratio_function
  exact ⟨⟨L,h₁,h₂,h₃,h₄,h₅,h₆⟩⟩

theorem local_change (pal : Published.palais) {x : Pair} (hx : x ∈ threeSphere)
    (hn : (E.collapse J x).1 ≠ 0) :
    ∃ D : SphereChange, D.f =ᶠ[𝓝[threeSphere] x] E.collapse J := by
  apply extend_near pal (fun _ => E.collapse_mem J) hx
  filter_upwards [self_mem_nhdsWithin, (E.collapse_cont J x hx).fst.eventually_ne hn] with y hy hy'
  exact ⟨E.regular J hy hy', fun z hz e => (E.collapse_injective J hy hz hy' e.symm).symm⟩

def pick (y : Pair) := open Classical in
  if h : y ∈ threeSphere then (E.onto_sphere J h).choose else 0

theorem pick_spec {y : Pair} (hy : y ∈ threeSphere) :
    E.pick J y ∈ threeSphere ∧ E.collapse J (E.pick J y) = y := by
  rw [pick,dite_eq_left hy]
  exact (E.onto_sphere J hy).choose_spec

theorem pick_eq {x y : Pair} (hx : x ∈ threeSphere) (hn : y.1 ≠ 0) (he : E.collapse J x = y) :
    E.pick J y = x := by
  obtain ⟨hp,hp'⟩ := E.pick_spec J (he ▸ E.collapse_mem J hx : y ∈ threeSphere)
  exact E.collapse_injective J hp hx (by rwa [hp']) (hp'.trans he.symm)

theorem pick_local (pal : Published.palais) {y : Pair} (hy : y ∈ threeSphere) (hn : y.1 ≠ 0) :
    ∃ D : SphereChange, D.f =ᶠ[𝓝[threeSphere] y] E.pick J := by
  obtain ⟨hx,hf⟩ := E.pick_spec J hy
  obtain ⟨D,hD⟩ := E.local_change J pal hx (by rwa [hf])
  have he : D.f (E.pick J y) = y :=
    (hD.eq_of_nhdsWithin hx).trans hf
  have hr : D.g y = E.pick J y := (congrArg D.g he.symm).trans (D.left hx)
  have ht : Tendsto D.g (𝓝[threeSphere] y) (𝓝[threeSphere] (E.pick J y)) := by
    rw [← hr]
    exact (D.contInv _ hy).tendsto_nhdsWithin D.back
  refine ⟨D.symm,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht.eventually hD,
    (continuous_fst.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he' hn'
  exact (E.pick_eq J (D.back hz) hn' (he'.symm.trans (D.right hz))).symm

theorem pick_cont (pal : Published.palais) :
    ContinuousOn (E.pick J) {y ∈ threeSphere | y.1 ≠ 0} := by
  intro y hy
  obtain ⟨D,hD⟩ := E.pick_local J pal hy.1 hy.2
  exact ((D.cont _ hy.1).congr_of_eventuallyEq hD.symm
    (hD.eq_of_nhdsWithin hy.1).symm).mono (sep_subset _ _)

end Exterior
end Elastic
