-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Reference
public import Elastic.Hemispheres

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open SphereCoords (Pair)
open Trefoil (threeSphere)
open Stereo (south north)

/-- The part of the Euclidean chart left by removing a closed spherical cell. -/
def leftover (D : SphereChange) (c : Space 3 → Pair) : Set (Space 3) :=
  {z | D.incl z ∉ c '' closedBall 0 1}

def ballLike (U : Set (Space 3)) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    ∃ f, smoothIso (closedBall 0 1) f ∧ f '' ball 0 1 = U ∧ f '' closedBall 0 1 = closure U

namespace sphereCell
variable {c : Space 3 → Pair} {K : Set (Space 3)}

theorem mem (h : sphereCell K c) {x : Space 3} (hx : x ∈ K) : c x ∈ threeSphere :=
  ((h.2 x hx).self_of_nhds).1

theorem coord (h : sphereCell K c) {x : Space 3} (hx : x ∈ K) : CoordinatesAt c x :=
  ((h.2 x hx).self_of_nhds).2

theorem continuous (h : sphereCell K c) : ContinuousOn c K :=
  fun _ hx => (h.coord hx).1.continuousAt.continuousWithinAt

theorem near (h : sphereCell (closedBall 0 1) c) {x : Space 3} (hx : x ∈ ball 0 1) :
    c '' ball 0 1 ∈ 𝓝[threeSphere] (c x) :=
  SphereAtlas.image_mem (h.coord (ball_subset_closedBall hx)) (by simp [Space])
    ((h.2 x (ball_subset_closedBall hx)).mono fun _ hy => hy.1) (isOpen_ball.mem_nhds hx)

theorem south_cell : sphereCell (closedBall 0 1) south :=
  ⟨Stereo.south_injective.injOn,fun _ _ => Eventually.of_forall
    fun z => ⟨Stereo.south_mem z,Stereo.coordinatesAt_south z⟩⟩

theorem complement (pal : Published.palais) (D : SphereChange)
    (h : sphereCell (closedBall 0 1) c) (hp : D.pole ∈ c '' ball 0 1) :
    ballLike (leftover D c) ∧ closure (leftover D c) = {z | D.incl z ∉ c '' ball 0 1} := by
  obtain ⟨A,hA⟩ := pal 0 1 one_pos south _ south_cell h
  let f := A.f ∘ north
  have hf (x) : f x ∈ threeSphere := A.maps (Stereo.north_mem x)
  have hc (x) : CoordinatesAt f x :=
    (A.regular (Stereo.north_mem x)).comp (Stereo.coordinatesAt_north x)
      (Eventually.of_forall Stereo.north_mem)
  have hi : Function.Injective f := fun x y he =>
    Stereo.north_injective (A.inj (Stereo.north_mem x) (Stereo.north_mem y) he)
  have hcompl (B C : Set (Space 3)) (hB : C ⊆ closedBall 0 1)
      (he : north '' B = threeSphere \ south '' C) :
      f '' B = threeSphere \ c '' C := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hf _,?_⟩
      rintro ⟨w,hw,hw'⟩
      have hy : north x ∈ threeSphere \ south '' C := he ▸ mem_image_of_mem _ hx
      exact hy.2 ⟨w,hw,A.inj (Stereo.south_mem _) (Stereo.north_mem _)
        ((hA (hB hw)).trans hw')⟩
    · rintro ⟨hy,hny⟩
      have hm : A.g y ∈ north '' B := by
        rw [he]
        refine ⟨A.back hy,?_⟩
        rintro ⟨w,hw,hw'⟩
        exact hny ⟨w,hw,(hA (hB hw)).symm.trans
          ((congrArg A.f hw').trans (A.right hy))⟩
      obtain ⟨x,hx,hx'⟩ := hm
      exact ⟨x,hx,(congrArg A.f hx').trans (A.right hy)⟩
  have hop := hcompl _ _ subset_rfl Stereo.north_ball_eq_compl
  have hcl := hcompl _ _ ball_subset_closedBall Stereo.north_closedBall_eq_compl
  have avoid (x : Space 3) (hx : x ∈ closedBall 0 1) : f x ≠ D.pole := by
    have hx' := mem_image_of_mem f hx
    rw [hcl] at hx'
    exact fun e => hx'.2 (e.symm ▸ hp)
  let ψ := D.proj ∘ f
  have hψ : ∀ᶠ x in 𝓝ˢ (closedBall (0:Space 3) 1), CoordinatesAt ψ x := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    filter_upwards [(hc x).1.continuousAt.eventually_ne (avoid _ hx)] with z hz
    exact D.proj_coordinates (hc z) (Eventually.of_forall hf) hz
  have heq (x : Space 3) (hx : x ∈ closedBall 0 1) : D.incl (ψ x) = f x :=
    D.incl_proj (hf x) (avoid x hx)
  have hinj : InjOn ψ (closedBall 0 1) := by
    intro x hx y hy e
    apply hi
    rw [← heq _ hx,← heq _ hy,e]
  have himg (B : Set (Space 3)) (hB : B ⊆ closedBall 0 1) :
      ψ '' B = D.incl ⁻¹' (f '' B) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(heq x (hB hx)).symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,D.incl_inj ((heq x (hB hx)).trans hx')⟩
  have hv : ψ '' ball 0 1 = leftover D c := by
    rw [himg _ ball_subset_closedBall,hop]
    exact Set.ext fun z => and_iff_right (D.incl_mem z)
  have hu : IsOpen (leftover D c) := by
    rw [← hv]
    exact isOpen_image_of_coordinates isOpen_ball fun x hx =>
      hψ.self_of_nhdsSet x (ball_subset_closedBall hx)
  have hcont : ContinuousOn ψ (closedBall 0 1) :=
    fun x hx => (hψ.self_of_nhdsSet x hx).1.continuousAt.continuousWithinAt
  have hk := (isCompact_closedBall _ _).image_of_continuousOn hcont
  have hclos : ψ '' closedBall 0 1 = closure (leftover D c) := by
    rw [← hv]
    apply Subset.antisymm _ (closure_minimal (image_mono ball_subset_closedBall) hk.isClosed)
    have hc' : ContinuousOn ψ (closure (ball 0 1)) := by
      rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
      exact hcont
    simpa only [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)] using hc'.image_closure
  refine ⟨⟨hu,hk.isBounded.subset (by rw [hclos]; exact subset_closure),
    ψ,smoothIso_closedBall hinj hψ,hv,hclos⟩,?_⟩
  rw [← hclos,himg _ subset_rfl,hcl]
  exact Set.ext fun z => and_iff_right (D.incl_mem z)

end sphereCell
end Elastic
