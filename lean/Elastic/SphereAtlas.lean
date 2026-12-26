-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Coordinates
public import Elastic.Stereo

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open Trefoil (threeSphere)
open SphereCoords (Pair)

theorem CoordinatesAt.image_mem {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {f : E → F} {x : E} (hf : CoordinatesAt f x) (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    {U : Set E} (hU : U ∈ 𝓝 x) : f '' U ∈ 𝓝 (f x) := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨D,hD⟩ := hf.equiv hd
  rw [← (hf.1.hasStrictFDerivAt hD (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map hU

namespace SphereAtlas

theorem local_projection {x : Pair} (hx : x ∈ threeSphere) :
    ∃ (p : Pair → Space 3) (s : Space 3 → Pair), ContDiffAt ℝ ∞ p x ∧
      ContDiff ℝ ∞ s ∧ (∀ᶠ y in 𝓝[threeSphere] x, s (p y) = y) := by
  by_cases h : x = Stereo.pole
  · subst x
    have he : -Stereo.pole ∈ threeSphere := by
      simp [Trefoil.threeSphere,Stereo.pole]
    have hn : -Stereo.pole ≠ Stereo.pole := by
      intro e
      have e' := congrArg (fun z : Pair => z.2.im) e
      norm_num [Stereo.pole] at e'
    refine ⟨fun y => Stereo.proj3 (-y),fun z => -Stereo.lift3 z,
      (Stereo.contDiffAt_proj3 he hn).comp _ contDiffAt_id.neg,
      Stereo.contDiff_lift3.neg,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuous_id.neg.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with y hy hn'
    have hy' : -y ∈ threeSphere := by simpa [Trefoil.threeSphere] using hy
    rw [Stereo.lift3_proj3 hy' hn',neg_neg]
  · refine ⟨Stereo.proj3,Stereo.lift3,Stereo.contDiffAt_proj3 hx h,Stereo.contDiff_lift3,?_⟩
    filter_upwards [self_mem_nhdsWithin,(eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds]
      with y hy hn
    exact Stereo.lift3_proj3 hy hn

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → Pair} {x : E}

theorem image_mem (hf : CoordinatesAt f x) (hd : Module.finrank ℝ E = 3)
    (hs : ∀ᶠ z in 𝓝 x, f z ∈ threeSphere) {U : Set E} (hU : U ∈ 𝓝 x) :
    f '' U ∈ 𝓝[threeSphere] (f x) := by
  obtain ⟨p,s,hp,hc,he⟩ := local_projection hs.self_of_nhds
  have ht : Tendsto f (𝓝 x) (𝓝[threeSphere] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf.1.continuousAt,hs⟩
  have hl := ht.eventually he
  have hpf := hf.comp_of_left hp hc.contDiffAt hl
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (Space 3) := by simp [Space,hd]
  have hi := hpf.image_mem hdim (inter_mem hU hl)
  filter_upwards [he,hp.continuousAt.continuousWithinAt.eventually hi] with y hy hy'
  obtain ⟨z,⟨hz,hz'⟩,eq⟩ := hy'
  exact ⟨z,hz,((show s (p (f z)) = f z from hz').symm.trans (congrArg s eq)).trans hy⟩

/-- Smooth local inverses on the sphere are expressed using ambient
extensions on a neighbourhood of the point. -/
def RegularAt (F : Pair → Pair) (x : Pair) : Prop :=
  ∃ f g : Pair → Pair, ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ g (F x) ∧
    ∀ᶠ y in 𝓝[threeSphere] x, F y = f y ∧ g (F y) = y

theorem transition {F : Pair → Pair} (hf : CoordinatesAt f x) (hg : CoordinatesAt g x)
    (hd : Module.finrank ℝ E = 3) (hs : ∀ᶠ z in 𝓝 x, f z ∈ threeSphere)
    (he : ∀ᶠ z in 𝓝 x, F (f z) = g z) : RegularAt F (f x) := by
  obtain ⟨p,hp,hp'⟩ := hf.2
  obtain ⟨q,hq,hq'⟩ := hg.2
  refine ⟨g ∘ p,f ∘ q,?_,?_,?_⟩
  · exact ContDiffAt.comp _ (show ContDiffAt ℝ ∞ g (p (f x)) by rw [hp'.self_of_nhds]; exact hg.1) hp
  · rw [he.self_of_nhds]
    exact ContDiffAt.comp _ (show ContDiffAt ℝ ∞ f (q (g x)) by rw [hq'.self_of_nhds]; exact hf.1) hq
  · filter_upwards [image_mem hf hd hs (he.and (hp'.and hq'))] with y hy
    obtain ⟨z,⟨hz,h₁,h₂⟩,rfl⟩ := hy
    simp [hz,h₁,h₂]

omit [FiniteDimensional ℝ E] in
theorem RegularAt.comp {F : Pair → Pair} {φ : E → Pair} (h : RegularAt F (φ x))
    (hc : CoordinatesAt φ x) (hm : ∀ᶠ z in 𝓝 x, φ z ∈ threeSphere) :
    CoordinatesAt (F ∘ φ) x := by
  obtain ⟨f,g,hf,hg,he⟩ := h
  have ht : Tendsto φ (𝓝 x) (𝓝[threeSphere] (φ x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.1.continuousAt,hm⟩
  have e := ht.eventually he
  obtain ⟨k,hk,hk'⟩ := hc.2
  refine ⟨(hf.comp _ hc.1).congr_of_eventuallyEq (e.mono fun y hy => hy.1),k ∘ g,?_,?_⟩
  · have hk₁ : ContDiffAt ℝ ∞ k (g (F (φ x))) := by rwa [e.self_of_nhds.2]
    exact hk₁.comp _ hg
  · filter_upwards [e,hk'] with z hz hz'
    simp only [Function.comp_apply,hz.2,hz']

end SphereAtlas
end Elastic
