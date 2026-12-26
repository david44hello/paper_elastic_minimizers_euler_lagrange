-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.ShortPreimage

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {Q U : Set X} {F : X → Y}

/-- The restriction of a continuous injection to a compact set has
a uniform inverse modulus, including when the compact set is empty. -/
theorem inverse_modulus (hQ : IsCompact Q) (hf : Continuous F) (hinj : InjOn F Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Q, ∀ y ∈ Q, dist (F x) (F y) < a → dist x y < ε := by
  let D := (Q ×ˢ Q) ∩ {p : X × X | ε ≤ dist p.1 p.2}
  have hc : IsCompact D := (hQ.prod hQ).inter_right (isClosed_le continuous_const (by fun_prop))
  have hpos : ∀ p ∈ D, 0 < dist (F p.1) (F p.2) := by
    intro p hp
    apply dist_pos.mpr
    intro h
    have he := hinj hp.1.1 hp.1.2 h
    have hb : ε ≤ dist p.1 p.2 := hp.2
    rw [he, dist_self] at hb
    exact hε.not_ge hb
  obtain ⟨a,ha,hmin⟩ := hc.exists_forall_le'
    (f := fun p => dist (F p.1) (F p.2)) (by fun_prop) hpos
  exact ⟨a, ha, fun x hx y hy hxy => lt_of_not_ge
    (fun hbad => hxy.not_ge (hmin (x,y) ⟨⟨hx,hy⟩,hbad⟩))⟩

/-- Uniform version of the collar estimate in Lemma 6.1. -/
theorem collar_estimate (hQ : IsCompact Q) (hU : IsOpen U) (hf : Continuous F)
    (hi : InjOn F (Q \ U)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ 4*c < δ ∧
      ∀ x ∈ Q \ K, ∀ y ∈ Q \ K, dist (F x) (F y) ≤ 2*c → dist x y ≤ δ/4 := by
  obtain ⟨a, ha, hpre⟩ := inverse_modulus (hQ.diff hU) hf hi
    (show 0 < δ/12 by positivity)
  obtain ⟨b, hb, hpost⟩ := uniformContinuousOn_iff.mp (hQ.uniformContinuousOn_of_continuous
    hf.continuousOn) (a/4) (by positivity)
  let η := min b (δ/12)
  have hη : 0 < η := lt_min hb (by positivity)
  let K := Q \ thickening η (Q \ U)
  let c := min (a/8) (δ/8)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c ≤ a/8 := min_le_left _ _
  have hc2 : c ≤ δ/8 := min_le_right _ _
  have hsub : K ⊆ U := by
    intro x hx
    by_contra h
    exact hx.2 (self_subset_thickening hη _ ⟨hx.1,h⟩)
  have hnear : ∀ x ∈ Q \ K, ∃ w ∈ Q \ U, dist x w < δ/12 ∧ dist (F x) (F w) < a/4 := by
    intro x hx
    have ht : x ∈ thickening η (Q \ U) := by
      by_contra hn
      exact hx.2 ⟨hx.1,hn⟩
    obtain ⟨w,hw,hd⟩ := mem_thickening_iff.mp ht
    exact ⟨w,hw, (lt_min_iff.mp hd).2, hpost _ hx.1 _ hw.1 (lt_min_iff.mp hd).1⟩
  refine ⟨K,hsub,hQ.diff isOpen_thickening,c,hc,by linarith,?_⟩
  intro x hx y hy hdist
  obtain ⟨u,hu,hxu,hXu⟩ := hnear x hx
  obtain ⟨v,hv,hyv,hYv⟩ := hnear y hy
  have huv : dist (F u) (F v) < a := by
    have ht := dist_triangle4 (F u) (F x) (F y) (F v)
    rw [dist_comm (F u) (F x)] at ht
    linarith
  have h := dist_triangle4 x u v y
  rw [dist_comm v y] at h
  linarith [hpre u hu v hv huv]

/-- The short-preimage lemma, for any connected preimage in Q. -/
theorem short_preimages [MeasurableSpace X] [BorelSpace X]
    (hQ : IsCompact Q) (hU : IsOpen U) (hf : Continuous F)
    (hi : InjOn F (Q \ U)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ 4*c < δ ∧
      ∀ S : Set Y, IsCompact S → F ⁻¹' S ⊆ Q → IsConnected (F ⁻¹' S) →
      diam S ≤ 2*c → (μH[1] : Measure X) (K ∩ F ⁻¹' S) < ENNReal.ofReal c →
      diam (F ⁻¹' S) < δ := by
  obtain ⟨K,hK,hkc,c,hc,hsmall,hmod⟩ := collar_estimate hQ hU hf hi hδ
  refine ⟨K,hK,hkc,c,hc,hsmall,?_⟩
  intro S hs hsub hconn hd hl
  rw [inter_comm] at hl
  refine short_preimage hconn hc hsmall ?_ hl
  intro x hx y hy
  exact hmod x ⟨hsub hx.1,hx.2⟩ y ⟨hsub hy.1,hy.2⟩
    ((dist_le_diam_of_mem hs.isBounded hx.1 hy.1).trans hd)

end Elastic
