-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Multiplicity
public import Elastic.CircleLength
public import Elastic.Removable

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Frobenius
namespace Elastic
variable {p : ℝ} {Y : Field 3} {U Q : Set (Space 3)}

theorem globalField.coarea (hc : Published.coareaSpace) (hp : 3 < p)
    (hY : globalField p Y) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (K : Set (Space 3)) (hK : K ⊆ U) (hm : MeasurableSet K) (z : Space 2) :
    cylinderCoarea Y K z := by
  have hmem : MemLp Y.grad (ENNReal.ofReal p) (volume.restrict U) :=
    memLp_of_bound_power (by linarith) hY.2.2.1.restrict
      ((lintegral_mono_set (subset_closure (s := U))).trans_lt (hY.2.2.2.1 _ hb.isCompact_closure))
  obtain ⟨hcont,hweak,_,hD,hLp⟩ := cylinder_coarea_data ho hY.1.continuousOn
    (globalField.sobolev_bounded hp hY hb) hmem z
  have hdata := hc U ho p (by linarith) _ _ hcont (fun _ _ => dist_nonneg) hweak hD hLp K hK hm
  intro w hm'
  obtain ⟨ha,hb',he⟩ := hdata w hm'
  refine ⟨ha,hb',?_⟩
  intro S hS
  have hh := he S hS
  simp only [cylGrad, cylindrical_minors] at hh
  exact hh

/-- Lemma 2.2 on any bounded open subset, including the length estimate
for an arbitrary Borel subset of the target. -/
theorem coarea_lemma (degree : Published.degreeSpace) (hc : Published.coareaSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x)
    (ho : IsOpen U) (hb : Bornology.IsBounded U) (z : Space 2) :
    (∀ᵐ x ∂volume.restrict U, 0 < circleJac Y z x ∧
      circleJac Y z x ≤ ENNReal.ofReal ‖cof (Y.grad x)‖) ∧
    cylinderCoarea Y U z ∧
    ∀ V : Set (Space 3), MeasurableSet V →
      ∀ᵐ v ∂radialPlane, (∫⁻ x, volumeJac Y x / circleJac Y z x
        ∂circleMeasure Y (U ∩ Y.val ⁻¹' V) z v.1 v.2) ≤ circleLength z V v ∧
        circleLength z V v ≤ ENNReal.ofReal (2 * Real.pi * v.2) := by
  have hvol := (degree _ hp _ hY _ hQ hfix).1
  have harea (K : Set (Space 3)) (hm : MeasurableSet K) :=
    fun V hv => area_of_degree (y := Y) (Y := Y) hvol (fun _ _ => rfl) (fun _ _ => rfl)
      hm (V := V) hv
  refine ⟨jacobian_bounds hY.jacMeas.restrict (ae_restrict_of_ae hY.2.2.2.2)
    (harea _ ho.measurableSet) z, globalField.coarea hc hp hY ho hb U subset_rfl ho.measurableSet z,?_⟩
  intro V hv
  have hm := ho.measurableSet.inter (hY.1.measurable hv)
  have hco := globalField.coarea hc hp hY ho hb _ inter_subset_left hm z
  have hj := measurable_circleJac (globalField.sobolev_bounded hp hY
    (hb.subset (inter_subset_left (t := Y.val ⁻¹' V)))) z
  have hle := area_cylinder hco hY.jacMeas.restrict hj (harea _ hm) hv (fun _ h => h.2)
    hm (m := circleLength z V) (fun _ hE hpos => (volume_circleLength hc z hv hE hpos).le)
  exact hle.and (circleLength_le hc z hv)

end Elastic
