-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.UniformPinch

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

variable {U V : Set (Space 3)} {Y Y₀ : Field 3}

/-- The prescribed exterior already accounts for the entire degree
over an exterior ball. A second, open piece of preimage is impossible. -/
theorem exterior_volume {X Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : Measure Z} [IsFiniteMeasureOnCompacts ρ] {U : Set X} {V : Set Z}
    {F G : X → Z} (hU : IsOpen U) (hUV : U = G ⁻¹' V)
    (hc : Continuous F) (hc₀ : Continuous G) (hout : EqOn F G Uᶜ)
    {μ ν : Measure X} [μ.IsOpenPosMeasure]
    (hd : ∀ S, MeasurableSet S → μ (F ⁻¹' S) = ρ S)
    (hd₀ : ∀ S, MeasurableSet S → ν (G ⁻¹' S) = ρ S)
    (hag : ∀ S, MeasurableSet S → S ⊆ Uᶜ → μ S = ν S) :
    MapsTo F U (closure V) := by
  intro x hx
  by_contra hn
  obtain ⟨r,hr,hb⟩ := isOpen_iff.mp (isClosed_closure (s := V)).isOpen_compl (F x) hn
  let B := ball (F x) r
  let S := U ∩ F ⁻¹' B
  let D := G ⁻¹' B
  have hB : MeasurableSet B := measurableSet_ball
  have ho : IsOpen S := hU.inter (isOpen_ball.preimage hc)
  have hpos : 0 < μ S := ho.measure_pos μ ⟨x,hx,mem_ball_self hr⟩
  have hD : D ⊆ Uᶜ := by
    intro a ha hu
    rw [hUV] at hu
    exact (show G a ∉ closure V from hb (show G a ∈ B from ha))
      (subset_closure (show G a ∈ V from hu))
  have hDm : MeasurableSet D := hc₀.measurable hB
  have hmass : μ D = ρ B := (hag D hDm hD).trans (hd₀ B hB)
  have hdis : Disjoint S D := disjoint_left.mpr (fun _ hs hd' => hD hd' hs.1)
  have hs : S ∪ D ⊆ F ⁻¹' B := by
    rintro a (h|h)
    · exact h.2
    · rw [mem_preimage, hout (hD h)]
      exact h
  have hle : μ (S ∪ D) ≤ ρ B := (measure_mono (μ := μ) hs).trans (hd B hB).le
  rw [measure_union hdis hDm, hmass] at hle
  have hfin : ρ B ≠ ∞ := measure_ball_lt_top.ne
  have hbad : μ S ≤ 0 := (ENNReal.add_le_add_iff_right hfin).mp
    (show μ S + ρ B ≤ 0 + ρ B by rw [zero_add]; exact hle)
  exact hpos.not_ge hbad

theorem extension_image (hU : IsOpen U) (hUV : U = Y₀.val ⁻¹' V)
    (hc : Continuous Y.val) (hc₀ : Continuous Y₀.val)
    (hout : extendsField Y₀ Y Uᶜ)
    (hd : volumeFormula Y) (hd₀ : volumeFormula Y₀)
    (hm : AEMeasurable (volumeJac Y) volume)
    (hp : ∀ᵐ x, 0 < (Y.grad x).det) :
    MapsTo Y.val U (closure V) := by
  have _ := open_pos_of_jac hm hp
  refine exterior_volume hU hUV hc hc₀ hout.1 hd hd₀ ?_
  intro S hs hsub
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  apply setLIntegral_congr_fun hs
  intro a ha
  rw [volumeJac,volumeJac,hout.2 (hsub ha)]

theorem extension_connected (hc : Continuous Y.val)
    {Q : Set (Space 3)} (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x)
    (hd : volumeFormula Y) (hm : AEMeasurable (volumeJac Y) volume)
    (hp : ∀ᵐ x, 0 < (Y.grad x).det)
    (hlocal : ∀ O : Set (Space 3), IsOpen O → Bornology.IsBounded O →
      ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (Y.val '' frontier O) →
        ∃ d : ℤ, (volume.withDensity (volumeJac Y)) (O ∩ Y.val ⁻¹' ball z r) =
          ENNReal.ofReal (d : ℝ) * volume (ball z r)) :
    ∀ S, IsCompact S → IsConnected S → IsConnected (Y.val ⁻¹' S) := by
  have _ := open_pos_of_jac hm hp
  have hproper := proper_of_eq_outside hc hQ.isBounded hfix
  have honto := onto_of_volume_formula hproper hd
  exact fun _ hS hconn => (connected_preimage hproper honto hlocal hd hS hconn).2.2

end Elastic
