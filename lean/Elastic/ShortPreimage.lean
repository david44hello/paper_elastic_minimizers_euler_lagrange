-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped MeasureTheory

private lemma lip_lt_of_connected {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {G K : Set X} (hG : IsConnected G) {c : ℝ} (hc : 0 < c)
    (hlen : (μH[1] : Measure X) (G ∩ K) < ENNReal.ofReal c)
    {f : X → ℝ} (hf : LipschitzWith 1 f)
    {x₀ : X} (hx₀ : x₀ ∈ G) (hf₀ : f x₀ = 0)
    (hvanish : ∀ z ∈ G \ K, f z = 0) :
    ∀ x ∈ G, f x < c := by
  intro x hx
  have h0 : (0 : ℝ) ∈ f '' G := ⟨x₀, hx₀, hf₀⟩
  have hfx : f x ∈ f '' G := ⟨x, hx, rfl⟩
  have hIcc : Icc 0 (f x) ⊆ f '' G :=
    (hG.isPreconnected.image f hf.continuous.continuousOn).Icc_subset h0 hfx
  have hsub : f '' G ⊆ f '' (G ∩ K) ∪ {0} := by
    rintro _ ⟨z, hzG, rfl⟩
    by_cases hzK : z ∈ K
    · exact Or.inl ⟨z, ⟨hzG, hzK⟩, rfl⟩
    · exact Or.inr (mem_singleton_iff.mpr (hvanish z ⟨hzG, hzK⟩))
  have hlt : ENNReal.ofReal (f x) < ENNReal.ofReal c := calc
    ENNReal.ofReal (f x) = (μH[1] : Measure ℝ) (Icc 0 (f x)) := by
      rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]
    _ ≤ (μH[1] : Measure ℝ) (f '' (G ∩ K) ∪ {0}) :=
      measure_mono (Subset.trans hIcc hsub)
    _ ≤ (μH[1] : Measure ℝ) (f '' (G ∩ K)) + (μH[1] : Measure ℝ) ({0} : Set ℝ) :=
      measure_union_le _ _
    _ = (μH[1] : Measure ℝ) (f '' (G ∩ K)) := by
      rw [hausdorffMeasure_real, Real.volume_singleton, add_zero]
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure X) (G ∩ K) :=
      hf.hausdorffMeasure_image_le (zero_le_one : (0 : ℝ) ≤ 1) (G ∩ K)
    _ = (μH[1] : Measure X) (G ∩ K) := by
      rw [ENNReal.rpow_one, ENNReal.coe_one, one_mul]
    _ < ENNReal.ofReal c := hlen
  exact (ENNReal.ofReal_lt_ofReal_iff hc).mp hlt

/-- When the part of a connected set outside K has small diameter,
a short intersection with K forces the whole set to be small. -/
theorem short_preimage {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {G K : Set X} (hG : IsConnected G)
    {δ c : ℝ} (hc : 0 < c) (hδ : 4 * c < δ)
    (hsmall : ∀ x ∈ G \ K, ∀ y ∈ G \ K, dist x y ≤ δ / 4)
    (hlen : (μH[1] : Measure X) (G ∩ K) < ENNReal.ofReal c) :
    diam G < δ := by
  by_cases hne : (G \ K).Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hne' : (G \ K).Nonempty := ⟨x₀, hx₀⟩
    have hdist : ∀ x ∈ G, infDist x (G \ K) < c :=
      lip_lt_of_connected hG hc hlen (lipschitz_infDist_pt (G \ K))
        hx₀.1 (infDist_zero_of_mem hx₀) (fun _ hz => infDist_zero_of_mem hz)
    have hle : diam G ≤ 2 * c + δ / 4 := by
      refine diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      rcases (infDist_lt_iff (x := x) (r := c) hne').mp (hdist x hx) with ⟨x', hx', hxx'⟩
      rcases (infDist_lt_iff (x := y) (r := c) hne').mp (hdist y hy) with ⟨y', hy', hyy'⟩
      have hxy' : dist x' y' ≤ δ / 4 := hsmall x' hx' y' hy'
      have h1 : dist x y ≤ dist x x' + dist x' y := dist_triangle x x' y
      have h2 : dist x' y ≤ dist x' y' + dist y' y := dist_triangle x' y' y
      have h3 : dist y' y = dist y y' := dist_comm y' y
      linarith
    linarith
  · rcases hG.nonempty with ⟨x₀, hx₀⟩
    have hdist : ∀ x ∈ G, dist x₀ x < c :=
      lip_lt_of_connected hG hc hlen (LipschitzWith.dist_right x₀)
        hx₀ (dist_self x₀) (fun z hz => False.elim (hne ⟨z, hz⟩))
    have hle : diam G ≤ 2 * c := by
      refine diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
      have hx' : dist x₀ x < c := hdist x hx
      have hy' : dist x₀ y < c := hdist y hy
      have h1 : dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      have h2 : dist x x₀ = dist x₀ x := dist_comm x x₀
      linarith
    linarith

end Elastic
