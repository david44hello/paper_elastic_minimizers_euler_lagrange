-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Obstructed

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- The analytic and lifting argument of Proposition 6.3. The reference
inverse g, ambient set Q, energy bound E and separation modulus κ are
fixed before the gap e and the deformation y are chosen. -/
theorem uniform_pinch {p q s κ : ℝ} {W : Density 3} {Q : Set (Space 3)}
    {F₀ g : Space 3 → Space 3} {E : ℝ≥0∞}
    (hq : 1 < q) (hs : 0 < s) (hw : W1 W) (hg : W2 W p q s)
    (hQ : IsCompact Q) (hd : discsInside Q) (hE : E < ∞)
    (hk : 0 < κ) (hginv : tubeInverse F₀ g) (hgQ : MapsTo g coreCircle Q)
    (hgc : ContinuousOn g tubeRegion) (hloop : longitudeCondition g) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∀ U V h (y Y : Field 3), IsOpen U → U ⊆ Q → cuts V e → U = F₀ ⁻¹' V →
      admissible U h W y → energy U W y ≤ E → extendsField Y y U →
      Continuous Y.val → volumeFormula Y → EqOn Y.val F₀ Uᶜ → InjOn Y.val Uᶜ →
      MapsTo Y.val U (closure V) → (∀ x ∉ Q, Y.val x = x) →
      (∀ x ∈ Q, ∀ w ∈ Q, dist x w < κ → dist (Y.val x) (Y.val w) < 3/20) →
      (∀ S, IsCompact S → IsConnected S → IsConnected (Y.val ⁻¹' S)) →
      (∀ K ⊆ U, MeasurableSet K → ∀ z, cylinderCoarea y K z) →
      regularCircles U y ∧ pinch U y ∧ discPinch U Y.val := by
  let δ := κ / 20
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hmod⟩ := uniformContinuousOn_iff.mp
    (tube_compact.uniformContinuousOn_of_continuous hgc) (δ/2) (half_pos hδ)
  let η := min (1/20) (a/4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1/20 := min_le_left _ _
  have hη2 : η ≤ a/4 := min_le_right _ _
  have hclose : ∀ x ∈ tubeRegion, ∀ w ∈ tubeRegion,
      dist x w ≤ 2*η → dist (g x) (g w) ≤ δ/2 := by
    intro x hx w hw' hdist
    exact (hmod _ hx _ hw' (by linarith)).le
  obtain ⟨a₀,ha₀,hselect⟩ := select_gap_arcs (half_pos hδ) hq hs hw hg
    (show volume Q < ∞ from hQ.measure_lt_top) hE
  refine ⟨min a₀ η,lt_min ha₀ hη,?_⟩
  intro e he he' U V h y Y ho hU hcuts hpre hy henergy hExt hcont hvol hout hi himg hfix hsep hconn hco
  have heη := (lt_min_iff.mp he').2
  have he1 : e < 1 := by linarith
  have hnear : ∀ x ∈ coreCircle, ∀ w ∈ coreCircle,
      dist x w ≤ 2*e → dist (g x) (g w) ≤ κ/4 := by
    intro x hx w hw' hdist
    have hh := hclose x (core_inside_tube hx) w (core_inside_tube hw') (by linarith)
    unfold δ at hh
    linarith
  let K := gapSource e y U
  have hK : K ⊆ U := inter_subset_left
  have hm : MeasurableSet K := by
    have hga : MeasurableSet (gapRegion e) := by
      apply measurableSet_le _ measurable_const
      fun_prop
    have heq : K = U ∩ Y.val ⁻¹' gapRegion e := by
      ext x
      change (x ∈ U ∧ y.val x ∈ gapRegion e) ↔ (x ∈ U ∧ Y.val x ∈ gapRegion e)
      by_cases hx : x ∈ U
      · rw [hExt.1 hx]
      · simp [hx]
    rw [heq]
    exact ho.measurableSet.inter (hcont.measurable hga)
  obtain ⟨P,_,hPQ,_,hshort,T,hTm,hT,hsec⟩ := hselect e he (lt_min_iff.mp he').1 U h y Y K
    (measure_mono hU) hy henergy hvol hExt hK hm (hco K hK hm 0) (fun _ hx => hx.2)
  have honto := onto_of_volume_formula (proper_of_eq_outside hcont hQ.isBounded hfix) hvol
  refine ⟨circle_estimates hw hy hvol hExt hco, pinch_of_discs hQ ho hcont hExt.1.symm hi
    hconn (H := g '' coreCircle) hδ hη hTm hT ?_⟩
  intro t ht
  obtain ⟨r,hr⟩ := hsec t ht
  exact disc_obstruction (hPQ hr) he he1 heη.le hδ (by unfold δ; linarith)
    hη1 hcuts hpre hout hginv hgQ hgc hloop hnear hclose hsep himg hfix hd honto hconn
    hExt.1.symm (hshort _ hr)

end Elastic
