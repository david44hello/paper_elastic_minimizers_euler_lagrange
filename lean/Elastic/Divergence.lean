-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Holder

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- The critical inverse power has infinite lower Lebesgue integral. -/
theorem power_diverges {c k : ℝ} (hc : 0 < c) (hk : 1 ≤ k) :
    (∫⁻ r in Ioo 0 c, ENNReal.ofReal r ^ (-k)) = ∞ := by
  by_contra h
  have hi : IntegrableOn (fun r : ℝ => r ^ (-k)) (Ioo 0 c) := by
    refine ⟨(measurable_id.pow_const (-k)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    apply lt_top_iff_ne_top.mpr
    convert h using 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _), ENNReal.ofReal_rpow_of_pos hr.1]
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc).mp hi
  linarith

/-- A common finite budget is impossible even if the centre can be
approximated only by a sequence, and the interval shrinks at its lower end. -/
theorem no_uniform_bound {c k : ℝ} (hc : 0 < c) (hk : 1 ≤ k)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {B : ℝ≥0∞} (hB : B < ∞)
    (bound : ∀ j, (∫⁻ r in Ioo (a j) c, ENNReal.ofReal r ^ (-k)) ≤ B) :
    False := by
  have hsub : Ioo 0 c ⊆ ⋃ j, Ioo (a j) c := by
    intro r hr
    obtain ⟨j, hj⟩ := (ha.eventually (gt_mem_nhds hr.1)).exists
    exact mem_iUnion.mpr ⟨j, hj, hr.2⟩
  have hd : Directed (· ⊆ ·) (fun j => Ioo (a j) c) := by
    intro i j
    rcases le_total (a i) (a j) with h | h
    · exact ⟨i, Subset.rfl, Ioo_subset_Ioo h le_rfl⟩
    · exact ⟨j, Ioo_subset_Ioo h le_rfl, Subset.rfl⟩
  have h := lintegral_mono_set (μ := volume) (f := fun r => ENNReal.ofReal r ^ (-k)) hsub
  rw [power_diverges hc hk, setLIntegral_iUnion_of_directed _ hd] at h
  exact hB.not_ge (h.trans (iSup_le bound))

/-- A lower fibre mass and upper area bound contradict finite uniform slice
budgets when the weighted exponent is critical or supercritical. -/
theorem slice_contradiction {c u m ν : ℝ} {a : ℕ → ℝ} {L C a₀ b₀ : ℝ≥0∞}
    (hc : 0 < c) (ht : Tendsto a atTop (𝓝 0)) (ha : ∀ j, 0 ≤ a j)
    (hm : 0 ≤ m) (hn : 0 ≤ ν) (hk : 1 ≤ u*m/(1+ν))
    (hL : L ≠ 0) (hL' : L ≠ ∞) (hC : C ≠ ∞) (ha₀ : a₀ ≠ ∞) (hb₀ : b₀ ≠ ∞)
    (h : ∀ j, ∃ A B : ℝ → ℝ≥0∞,
      AEMeasurable A (volume.restrict (Ioo (a j) c)) ∧
      AEMeasurable B (volume.restrict (Ioo (a j) c)) ∧
      (∫⁻ r in Ioo (a j) c, A r) ≤ a₀ ∧ (∫⁻ r in Ioo (a j) c, B r) ≤ b₀ ∧
      ∀ᵐ r ∂volume.restrict (Ioo (a j) c),
        L ≤ B r * (C * ENNReal.ofReal r ^ u) ^ m * A r ^ ν) :
    False := by
  refine no_uniform_bound hc hk ht
    (B := (L⁻¹ * C ^ m) ^ (1/(1+ν)) * (b₀ ^ (1/(1+ν)) * a₀ ^ (ν/(1+ν)))) ?_ ?_
  · apply ENNReal.mul_lt_top
    · exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hL) (ENNReal.rpow_ne_top_of_nonneg hm hC))
    · exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hb₀)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ha₀)
  · intro j
    obtain ⟨A, B, hA, hB, hα, hβ, hp⟩ := h j
    exact radius_integrated hL hL' (ha j) hm hn hA hB hα hβ hp

/-- The pointwise input in the plane and in the stress argument of Section 7.
The Jacobian can be arbitrarily small but is positive almost everywhere
on the fibre. No finiteness of either stress or cofactor budget is assumed. -/
theorem stress_slice {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d J : X → ℝ≥0∞} (hd : AEMeasurable d μ) (hJ : AEMeasurable J μ)
    (hpos : ∀ᵐ x ∂μ, d x ≠ 0 ∧ d x ≠ ∞ ∧ J x ≠ 0 ∧ J x ≠ ∞)
    {s q : ℝ} (hs : 0 < s) (hq : 1 < q)
    {l M : ℝ≥0∞} (hl : l ≤ μ univ) (hM : (∫⁻ x, d x / J x ∂μ) ≤ M) :
    l ^ (1 + (s+1) + (s+1)/(q-1)) ≤
      (∫⁻ x, d x ^ (-(s+1)) ∂μ) * M ^ (s+1) *
      (∫⁻ x, J x ^ (q-1) ∂μ) ^ ((s+1)/(q-1)) := by
  have hq' : 0 < q - 1 := by linarith
  have hm : 0 ≤ s + 1 := by positivity
  have hn : 0 ≤ (s+1)/(q-1) := by positivity
  have h := fiber_bound hd hJ hpos hm hn (q := q) (τ := 0)
    (by rw [zero_add, mul_div_cancel₀ _ hq'.ne'])
  simp only [neg_zero, ENNReal.rpow_zero, mul_one] at h
  refine (ENNReal.rpow_le_rpow hl (by positivity)).trans (h.trans ?_)
  gcongr

/-- A bounded slice Jacobian gives the two-factor estimate in the
Lavrentiev argument. This also works at s = 1. -/
theorem lipschitz_slice {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {d J : X → ℝ≥0∞} (hd : AEMeasurable d μ) (hJ : AEMeasurable J μ)
    (hpos : ∀ᵐ x ∂μ, d x ≠ 0 ∧ d x ≠ ∞ ∧ J x ≠ 0 ∧ J x ≠ ∞)
    {s : ℝ} (hs : 0 < s)
    {l M K : ℝ≥0∞} (hl : l ≤ μ univ) (hM : (∫⁻ x, d x / J x ∂μ) ≤ M)
    (hK : ∀ᵐ x ∂μ, J x ≤ K) :
    l ^ (1+s) ≤ (K ^ (1+s) * (∫⁻ x, d x ^ (-s) / J x ∂μ)) * M ^ s := by
  have hf : AEMeasurable (fun x => d x ^ (-s) / J x) μ := (hd.pow_const (-s)).div hJ
  have hs1 : 0 ≤ 1+s := by positivity
  have h := holder_power ((hJ.pow_const (1+s)).mul hf) (hd.div hJ)
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hs.le (le_refl (0 : ℝ)) (by
    filter_upwards [hpos] with x hx
    simp only [ENNReal.rpow_zero, mul_one]
    have hcan := cancel_powers hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hs.le
      (τ := 1) (ν := 1+s) (q := 2) (by ring)
    rw [ENNReal.rpow_neg_one, show (2:ℝ)-1 = 1 by norm_num, ENNReal.rpow_one] at hcan
    change J x ^ (1+s) * (d x ^ (-s) / J x) * (d x / J x) ^ s = 1
    rw [div_eq_mul_inv (d x ^ (-s)), mul_assoc, mul_comm (J x ^ (1+s))]
    exact hcan)
  simp only [add_zero, ENNReal.rpow_zero, mul_one] at h
  refine (ENNReal.rpow_le_rpow hl hs1).trans (h.trans ?_)
  refine mul_le_mul' ?_ (ENNReal.rpow_le_rpow hM hs.le)
  rw [← lintegral_const_mul'' _ hf]
  refine lintegral_mono_ae ?_
  filter_upwards [hK] with x hx
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hx hs1) _

end Elastic
