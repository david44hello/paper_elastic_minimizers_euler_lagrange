-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Area
public import Elastic.Divergence

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

/-- On the crossing strip, the two coarea budgets and the degree bound
force the singular term in the stress to have infinite integral. -/
theorem plane_blowup (degree : Published.degreePlane) (coarea : Published.coareaPlane)
    {p s : ℝ} (hp : 2 < p) (hs : 0 < s) {y : Field 2} (hy : positiveSquare p y)
    (he : EqOn y.val datum (frontier square)) (hz : positiveSquare p comparison)
    {K : Set (Space 2)} (hK : K ⊆ square) (hkc : IsCompact K)
    (hl : ∀ t : ℝ, |t| < 1/4 → 1 ≤ level y K t univ) :
    (∫⁻ x in K, volumeJac y x ^ (-(s+1)) * ENNReal.ofReal ‖y.grad x‖) = ∞ := by
  by_contra hfin
  let A := fun t => ∫⁻ x, rowLength y x ^ (p-1) ∂level y K t
  let B := fun t => ∫⁻ x, volumeJac y x ^ (-(s+1)) ∂level y K t
  have hdom := Measure.restrict_mono hK (le_refl (volume : Measure (Space 2)))
  have hJ := (row_measurable hy).mono_measure hdom
  have hd := (jac_measurable hy).mono_measure hdom
  have hco := coarea p hp y hy K hkc hK
  obtain ⟨_,hA,ha⟩ := hco _ (hJ.pow_const (p-1))
  obtain ⟨_,hB,hb⟩ := hco _ (hd.pow_const (-(s+1)))
  have hα : (∫⁻ t, A t) < ∞ := ha.trans_lt (row_budget hp hy hK)
  have hβ : (∫⁻ t, B t) < ∞ := by
    refine hb.trans_lt (lt_of_le_of_lt (lintegral_mono ?_) (lt_top_iff_ne_top.mpr hfin))
    intro x
    exact mul_le_mul_right (row_le y x) _
  have hq : 0 < p - 1 := by linarith
  refine slice_contradiction (c := 1/4) (a := fun _ => 0) (u := 2)
    (m := s+1) (ν := (s+1)/(p-1)) (L := 1) (C := 2)
    (by norm_num) tendsto_const_nhds (fun _ => le_rfl) (by positivity) (by positivity)
    (critical_plane hp hs).le one_ne_zero ENNReal.one_ne_top (by norm_num) hα.ne hβ.ne ?_
  intro j
  refine ⟨A, B, hA.restrict, hB.restrict, setLIntegral_le_lintegral _ _,
    setLIntegral_le_lintegral _ _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (area_on_levels degree coarea hp hy he hz hK hkc),
    ae_restrict_of_ae (hco _ hd).1, ae_restrict_of_ae (hco _ hJ).1,
    ae_restrict_of_ae (transfer_to_levels coarea hp hy hK hkc (good_rows hy))]
    with t ht hbound hdt hJt hgood
  have hl' : 1 ≤ level y K t univ := hl t (by rw [abs_of_pos ht.1]; exact ht.2)
  have h := stress_slice (level y K t) hdt hJt hgood hs (by linarith : 1 < p) hl' hbound
  rw [ENNReal.one_rpow, ENNReal.ofReal_pow ht.1.le] at h
  simpa only [ENNReal.rpow_ofNat] using h

end Elastic
