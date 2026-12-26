-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.CylDerivative
public import Elastic.Paste

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

theorem cylindrical_minors (A : Mat 3) (w : Space 2) :
    minors (cylRows w A) = radialMinor A w := by
  ext j
  fin_cases j <;> simp [minors, cylRows, radialMinor, cof, Matrix.adjugate_fin_three] <;> ring

theorem memLp_of_bound_power {E : Type*} [NormedAddCommGroup E]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → E}
    {p : ℝ} (hp : 0 < p) (hf : AEStronglyMeasurable f μ)
    (h : (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂μ) < ∞) :
    MemLp f (ENNReal.ofReal p) μ := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, ofReal_norm] at h
  exact h

theorem cylinder_coarea (hc : Published.coareaSpace) {p q s : ℝ} (hp : 3 < p)
    {W : Density 3} (hw : W1 W) (hg : W2 W p q s)
    {U : Set (Space 3)} (ho : IsOpen U) (hU : volume U < ∞)
    {y : Field 3} {h : Space 3 → Space 3} (hy : admissible U h W y)
    (K : Set (Space 3)) (hK : K ⊆ U) (hm : MeasurableSet K) (z : Space 2) :
    cylinderCoarea y K z := by
  have hfin := finite_growth hg hw hU hy (F := fun A => ‖A‖ ^ p)
    (fun _ hx => le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hmem := memLp_of_bound_power (by linarith : 0 < p)
    hy.2.2.1.2.1.aestronglyMeasurable hfin
  obtain ⟨hcont,hweak,_,hD,hLp⟩ :=
    cylinder_coarea_data ho (hy.1.mono subset_closure) hy.2.2.1 hmem z
  have hdata := hc U ho p (by linarith) _ _ hcont (fun _ _ => dist_nonneg)
    hweak hD hLp K hK hm
  intro w hm'
  obtain ⟨ha,hb,he⟩ := hdata w hm'
  refine ⟨ha,hb,?_⟩
  intro S hS
  have hh := he S hS
  simp only [cylGrad, cylindrical_minors] at hh
  exact hh

end Elastic
