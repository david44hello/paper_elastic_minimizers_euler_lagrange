-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PinchPoint
public import Elastic.CircleEstimates

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- In a T₁ space, a nonempty connected fibre covered by two regions of
injectivity has at most two points and hence is a singleton. -/
theorem injective_pasting {X Z : Type*} [TopologicalSpace X] [T1Space X] {f : X → Z}
    {U : Set X} (h₁ : InjOn f U) (h₂ : InjOn f Uᶜ)
    (hc : ∀ z, IsConnected (f ⁻¹' {z})) : Function.Injective f := by
  intro x y hxy
  by_contra hne
  let G := f ⁻¹' {f y}
  have hsub (V : Set X) (hi : InjOn f V) : (G ∩ V).Subsingleton := by
    intro a ha b hb
    exact hi ha.2 hb.2 ((show f a = f y from ha.1).trans (show f b = f y from hb.1).symm)
  have hfin : G.Finite := by
    have hh := (hsub U h₁).finite.union (hsub Uᶜ h₂).finite
    rwa [← inter_union_distrib_left, union_compl_self, inter_univ] at hh
  exact ((hc (f y)).isPreconnected.infinite_of_nontrivial
    ⟨x, hxy, y, rfl, hne⟩) hfin

/-- A filling obstruction rules out injectivity. If the extension were
injective, compactness would force uniformly small lifts of small circles. -/
theorem noninjective_of_obstruction {Q H : Set (Space 3)} {F : Space 3 → Space 3}
    (hQ : IsCompact Q) (hf : Continuous F)
    {δ η t : ℝ} (hδ : 0 < δ) (hη : 0 < η) (ho : obstructed F Q H δ η t) :
    ¬ InjOn F Q := by
  intro hi
  obtain ⟨a,ha,hsmall⟩ := inverse_modulus hQ hf hi hδ
  obtain ⟨r,_,hr,hηr,hR,hpre,f,hf',hRf,hff,hfill⟩ := ho
  let R := fun v => {x | F x = horizontal t v}
  obtain ⟨p,_,hp⟩ := exists_point_long_circles hr hδ hηr (R := R)
    hR hf' hRf hff (fun v hv w hw => (hpre v hv w hw).2) hfill
  let ρ := min (a/3) (η/2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρη : ρ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  obtain ⟨v,hv,u,hu,b,hb,b',hb',hd⟩ := hp p ρ hρ hρη (mem_ball_self hρ)
  have hdist : dist (F b) (F b') < a := by
    rw [show F b = horizontal t v from hb, show F b' = horizontal t u from hb',
      (horizontal_isometry t).dist_eq]
    have hv' := mem_sphere.mp hv.2
    have hu' := mem_sphere.mp hu.2
    have hρ' : ρ ≤ a/3 := min_le_left _ _
    linarith [dist_triangle_right v u p]
  exact hd.not_ge (hsmall b (hpre _ hv.1 _ hb).1 b' (hpre _ hu.1 _ hb').1 hdist).le

/-- Assemble the last steps of Proposition 6.3 for a family of
obstructed discs and a map with connected preimages. -/
theorem pinch_of_discs {U Q H : Set (Space 3)} {F : Space 3 → Space 3}
    {y : Field 3} (hQ : IsCompact Q) (hU : IsOpen U) (hf : Continuous F)
    (he : EqOn F y.val U) (hi : InjOn F Uᶜ)
    (hconn : ∀ S, IsCompact S → IsConnected S → IsConnected (F ⁻¹' S))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {T : Set ℝ} (hm : MeasurableSet T) (hpos : 0 < volume T)
    (hT : ∀ t ∈ T, obstructed F Q H δ η t) :
    pinch U y ∧ discPinch U F := by
  obtain ⟨K,hK,hc,c,hc',hl⟩ := pinch_from_obstruction hQ hU hf
    (hi.mono (show Q \ U ⊆ Uᶜ from fun _ hx => hx.2)) hconn hδ hη hT
  have hsub : T ⊆ Ioo (-(1/16)) (1/16) := by
    intro t ht
    obtain ⟨_,hb,_⟩ := hl t ht
    exact hb.1
  refine ⟨⟨?_,K,hK,hc,T,hpos.ne',c,hc',hl.whole (he.mono hK)⟩,
    K,hK,hc,T,hm,hpos,hsub,c,hc',hl⟩
  intro hinj
  have hu : InjOn F U := by
    intro a ha b hb hab
    exact hinj (subset_closure ha) (subset_closure hb) ((he ha).symm.trans (hab.trans (he hb)))
  have hg := injective_pasting hu hi (fun _ => hconn _ isCompact_singleton isConnected_singleton)
  obtain ⟨t,ht⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact noninjective_of_obstruction hQ hf hδ hη (hT t ht) hg.injOn

end Elastic
