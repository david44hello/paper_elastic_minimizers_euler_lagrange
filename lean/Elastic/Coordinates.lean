-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace Elastic

section Coordinates
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace CoordinatesAt
variable {f : E → F} {g : F → G} {x : E}

theorem comp (hg : CoordinatesAt g (f x)) (hf : CoordinatesAt f x) :
    CoordinatesAt (g ∘ f) x := by
  obtain ⟨hc,φ,hφ,hf'⟩ := hf
  obtain ⟨hd,ψ,hψ,hg'⟩ := hg
  refine ⟨hd.comp x hc,φ ∘ ψ,?_,?_⟩
  · exact ContDiffAt.comp _ (hg'.self_of_nhds.symm ▸ hφ) hψ
  · filter_upwards [hf',hc.continuousAt.eventually hg'] with y hy hy'
    simp only [Function.comp_apply,hy',hy]

theorem comp_of_left (hf : CoordinatesAt f x) (hg : ContDiffAt ℝ ∞ g (f x))
    {ψ : G → F} (hψ : ContDiffAt ℝ ∞ ψ (g (f x)))
    (he : ∀ᶠ y in 𝓝 x, ψ (g (f y)) = f y) : CoordinatesAt (g ∘ f) x := by
  obtain ⟨hc,φ,hφ,hf'⟩ := hf
  refine ⟨hg.comp x hc,φ ∘ ψ,?_,?_⟩
  · have h : ContDiffAt ℝ ∞ φ (ψ (g (f x))) := by rwa [he.self_of_nhds]
    exact h.comp _ hψ
  · filter_upwards [hf',he] with y hy hy'
    simp only [Function.comp_apply,hy',hy]

theorem prod {u : G} {h : G → G} (hf : CoordinatesAt f x) (hh : CoordinatesAt h u) :
    CoordinatesAt (Prod.map f h) (x,u) := by
  obtain ⟨hc,φ,hφ,hf'⟩ := hf
  obtain ⟨hd,ψ,hψ,hh'⟩ := hh
  refine ⟨(hc.comp _ contDiffAt_fst).prodMk (hd.comp _ contDiffAt_snd),Prod.map φ ψ,
    (hφ.comp (f x,h u) contDiffAt_fst).prodMk (hψ.comp (f x,h u) contDiffAt_snd),?_⟩
  filter_upwards [(continuous_fst.tendsto (x,u)).eventually hf',
    (continuous_snd.tendsto (x,u)).eventually hh'] with y hy hy'
  exact Prod.ext hy hy'

theorem prod_id (hf : CoordinatesAt f x) (u : G) :
    CoordinatesAt (Prod.map f (@id G)) (x,u) :=
  hf.prod ⟨contDiffAt_id,id,contDiffAt_id,Eventually.of_forall fun _ => rfl⟩

theorem of_equiv [CompleteSpace E] (hc : ContDiffAt ℝ ∞ f x) {D : E ≃L[ℝ] F}
    (hd : HasFDerivAt f (D : E →L[ℝ] F) x) : CoordinatesAt f x := by
  let e := hc.toOpenPartialHomeomorph f hd (by simp)
  have h : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  exact ⟨hc,e.symm,hc.to_localInverse hd (by simp),
    (e.open_source.eventually_mem h).mono fun y hy => e.left_inv hy⟩

theorem fderiv_injective (hf : CoordinatesAt f x) : Function.Injective (fderiv ℝ f x) := by
  obtain ⟨hc,φ,hφ,hf'⟩ := hf
  have h : φ ∘ f =ᶠ[𝓝 x] id := hf'
  have he := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (hφ.differentiableAt (by simp)) (hc.differentiableAt (by simp)),
    fderiv_id] at he
  exact Function.LeftInverse.injective (g := fderiv ℝ φ (f x)) (fun v =>
    DFunLike.congr_fun he v)

theorem equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : CoordinatesAt f x) (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ D : E ≃L[ℝ] F, HasFDerivAt f (D : E →L[ℝ] F) x := by
  have hinj : Function.Injective (fderiv ℝ f x : E →ₗ[ℝ] F) := hf.fderiv_injective
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv,?_⟩
  have h : ((LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv :
      E →L[ℝ] F) = fderiv ℝ f x := ContinuousLinearMap.ext fun _ => rfl
  rw [h]
  exact (hf.1.differentiableAt (by simp)).hasFDerivAt

theorem transition {k : E → G} [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : CoordinatesAt f x) (hk : CoordinatesAt k x)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : ∀ᶠ y in 𝓝 x, g (f y) = k y) : CoordinatesAt g (f x) := by
  obtain ⟨D,hD⟩ := hf.equiv hdim
  have := FiniteDimensional.completeSpace ℝ E
  let e := hf.1.toOpenPartialHomeomorph f hD (by simp)
  have hs : x ∈ e.source := hf.1.mem_toOpenPartialHomeomorph_source hD (by simp)
  have ht := e.map_source hs
  have he : ContDiffAt ℝ ∞ e.symm (e x) := by
    refine e.contDiffAt_symm (f₀' := D) ht ?_ ?_
    · rw [e.left_inv hs]; exact hD
    · rw [e.left_inv hs]; exact hf.1
  have hg : g =ᶠ[𝓝 (e x)] k ∘ e.symm := by
    have h' : ∀ᶠ z in 𝓝 (e.symm (e x)), g (e z) = k z := by rw [e.left_inv hs]; exact h
    filter_upwards [e.open_target.eventually_mem ht,he.continuousAt.eventually h'] with z hz hz'
    rw [e.right_inv hz] at hz'
    exact hz'
  obtain ⟨hK,l,hl,hk'⟩ := hk
  have he' : ContDiffAt ℝ ∞ k (e.symm (e x)) := by rwa [e.left_inv hs]
  refine ⟨(he'.comp _ he).congr_of_eventuallyEq hg,f ∘ l,?_,?_⟩
  · rw [h.self_of_nhds]
    exact ContDiffAt.comp _ (show ContDiffAt ℝ ∞ f (l (k x)) by rw [hk'.self_of_nhds]; exact hf.1) hl
  · have h' : ∀ᶠ z in 𝓝 (e.symm (e x)), l (k z) = z := by rw [e.left_inv hs]; exact hk'
    filter_upwards [hg,he.continuousAt.eventually h',e.open_target.eventually_mem ht] with z hz hz' hz''
    rw [Function.comp_apply,hz,Function.comp_apply,hz']
    exact e.right_inv hz''

end CoordinatesAt
end Coordinates

theorem smooth_scalar_inverse {𝕜 : Type} [RCLike 𝕜]
    {f : 𝕜 → 𝕜} {x d : 𝕜} (hc : ContDiffAt 𝕜 ∞ f x) (hd : HasDerivAt f d x) (hn : d ≠ 0) :
    ∃ g : 𝕜 → 𝕜, ContDiffAt 𝕜 ∞ g (f x) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y := by
  have D := hd.hasFDerivAt_equiv hn
  let e := hc.toOpenPartialHomeomorph f D (by simp)
  have hs : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source D (by simp)
  exact ⟨e.symm,hc.to_localInverse D (by simp),
    (e.open_source.eventually_mem hs).mono fun y hy => e.left_inv hy⟩

end Elastic
