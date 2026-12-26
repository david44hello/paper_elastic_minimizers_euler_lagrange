-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Three weighted factors whose product is one on the slice. -/
theorem weighted_three {f g h : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (hone : ∀ᵐ x ∂μ, f x ^ a * g x ^ b * h x ^ c = 1) :
    μ univ ≤ (∫⁻ x, f x ∂μ) ^ a * (∫⁻ x, g x ∂μ) ^ b * (∫⁻ x, h x ∂μ) ^ c := by
  have hld := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := ![f,g,h]) (p := ![a,b,c])
    (by intro i _; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_succ, ← add_assoc] using hsum)
    (by intro i _; fin_cases i <;> assumption)
  have hm : (∫⁻ x, f x ^ a * g x ^ b * h x ^ c ∂μ) = μ univ := by
    rw [lintegral_congr_ae hone, lintegral_const, one_mul]
  rw [← hm]
  simpa [Fin.prod_univ_succ, ← mul_assoc] using hld

/-- Multiplicative cancellation on the good part of each fibre. -/
theorem cancel_powers {d J : ℝ≥0∞} (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hJ : J ≠ 0) (hJ' : J ≠ ∞)
    {m τ ν q : ℝ} (hm : 0 ≤ m) (hcancel : (q - 1) * ν = τ + m) :
    d ^ (-m) * J ^ (-τ) * (d / J) ^ m * (J ^ (q - 1)) ^ ν = 1 := by
  rw [ENNReal.div_rpow_of_nonneg _ _ hm, div_eq_mul_inv, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_mul, hcancel, ENNReal.rpow_add _ _ hJ hJ']
  calc
    _ = (d ^ (-m) * d ^ m) * (J ^ (-τ) * J ^ (-m) * J ^ (τ + m)) := by
          rw [ENNReal.rpow_add τ m hJ hJ']
          ac_rfl
    _ = _ := by
          rw [← ENNReal.rpow_add _ _ hd hd', ← ENNReal.rpow_add _ _ hJ hJ',
              ← ENNReal.rpow_add _ _ hJ hJ']
          rw [show -τ + -m + (τ+m) = 0 by ring, neg_add_cancel]
          simp

/-- The unnormalised form avoids taking ratios of possibly infinite
integrals. The powers m and ν are the exponents relative to the first. -/
theorem holder_power {f g h : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h μ)
    {m ν : ℝ} (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hone : ∀ᵐ x ∂μ, f x * g x ^ m * h x ^ ν = 1) :
    μ univ ^ (1 + m + ν) ≤
      (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) ^ m * (∫⁻ x, h x ∂μ) ^ ν := by
  let T : ℝ := 1 + m + ν
  have hT : 0 < T := by unfold T; positivity
  have ht := inv_pos.mpr hT
  have hsum : T⁻¹ + m*T⁻¹ + ν*T⁻¹ = 1 := by
    rw [show T⁻¹ + m*T⁻¹ + ν*T⁻¹ = T*T⁻¹ by unfold T; ring, mul_inv_cancel₀ hT.ne']
  refine (ENNReal.le_rpow_inv_iff hT).mp ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  refine weighted_three hf hg hh ht.le (mul_nonneg hm ht.le) (mul_nonneg hν ht.le) hsum ?_
  filter_upwards [hone] with x hx
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ← ENNReal.rpow_mul,
    ENNReal.one_rpow] using congrArg (fun z : ℝ≥0∞ => z ^ T⁻¹) hx

/-- Apply the same three factors to stress (τ = 0) and to the
preimage of the gap (τ = 1). -/
theorem fiber_bound {d J : X → ℝ≥0∞}
    (hd : AEMeasurable d μ) (hJ : AEMeasurable J μ)
    (hpos : ∀ᵐ x ∂μ, d x ≠ 0 ∧ d x ≠ ∞ ∧ J x ≠ 0 ∧ J x ≠ ∞)
    {m τ ν q : ℝ} (hm : 0 ≤ m) (hν : 0 ≤ ν) (hcancel : (q - 1) * ν = τ + m) :
    μ univ ^ (1 + m + ν) ≤
      (∫⁻ x, d x ^ (-m) * J x ^ (-τ) ∂μ) * (∫⁻ x, d x / J x ∂μ) ^ m *
      (∫⁻ x, J x ^ (q-1) ∂μ) ^ ν := by
  refine holder_power ((hd.pow_const _).mul (hJ.pow_const _)) (hd.div hJ)
    (hJ.pow_const _) hm hν ?_
  filter_upwards [hpos] with x hx
  exact cancel_powers hx.1 hx.2.1 hx.2.2.1 hx.2.2.2 hm hcancel

/-- The critical power for stress in dimension three, equality included. -/
theorem critical_three {q s : ℝ} (hq : 2 < q) (hs : 1 / (q - 2) ≤ s) :
    1 ≤ (s + 1) / (1 + (s + 1) / (q - 1)) := by
  have h : 0 < q - 2 := by linarith
  have h' : 0 < q - 1 := by linarith
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have h1 := (div_le_iff₀ h).mp hs
  rw [le_div_iff₀ (by positivity), one_mul, add_comm 1, add_le_add_iff_right,
    div_le_iff₀ h']
  nlinarith

/-- The quadratic width of the planar cusp makes the power supercritical. -/
theorem critical_plane {p s : ℝ} (hp : 2 < p) (hs : 0 < s) :
    1 < 2 * (s + 1) / (1 + (s + 1) / (p - 1)) := by
  have h : 1 < p - 1 := by linarith
  have h' : (s + 1) / (p - 1) < s + 1 :=
    div_lt_self (by linarith) h
  have hp' : 0 < p - 1 := by linarith
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem radius_pointwise {A B L C r : ℝ≥0∞} {m ν u : ℝ}
    (hL : L ≠ 0) (hL' : L ≠ ∞) (hr : r ≠ 0) (hr' : r ≠ ∞)
    (hm : 0 ≤ m) (hn : 0 ≤ ν)
    (h : L ≤ B * (C * r ^ u) ^ m * A ^ ν) :
    r ^ (-(u * m / (1 + ν))) ≤
      (L⁻¹ * C ^ m) ^ (1 / (1+ν)) *
      (B ^ (1 / (1+ν)) * A ^ (ν / (1+ν))) := by
  have H : r ^ (-(u * m)) ≤ (L⁻¹ * C ^ m) * (B * A ^ ν) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hm, ← ENNReal.rpow_mul] at h
    calc
      _ = L⁻¹ * L * r ^ (-(u*m)) := by rw [ENNReal.inv_mul_cancel hL hL', one_mul]
      _ ≤ L⁻¹ * (B * (C ^ m * r ^ (u*m)) * A ^ ν) * r ^ (-(u*m)) := by gcongr
      _ = (L⁻¹ * C ^ m) * (B * A ^ ν) * (r ^ (u*m) * r ^ (-(u*m))) := by ac_rfl
      _ = _ := by rw [← ENNReal.rpow_add _ _ hr hr', add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have ht : 0 ≤ 1 / (1+ν) := by positivity
  have hp := ENNReal.rpow_le_rpow H ht
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht, ENNReal.mul_rpow_of_nonneg B _ ht,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul A,
    show -(u*m) * (1/(1+ν)) = -(u*m/(1+ν)) by ring,
    show ν * (1/(1+ν)) = ν/(1+ν) by ring] at hp
  exact hp

/-- The second application of Hölder. The right hand side depends only on
the total budgets, even when the centre of the circles changes. -/
theorem radius_integrated {A B : ℝ → ℝ≥0∞} {a c m ν u : ℝ}
    {L C a₀ b₀ : ℝ≥0∞} (hL : L ≠ 0) (hL' : L ≠ ∞)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hn : 0 ≤ ν)
    (hA : AEMeasurable A (volume.restrict (Ioo a c)))
    (hB : AEMeasurable B (volume.restrict (Ioo a c)))
    (hα : (∫⁻ r in Ioo a c, A r) ≤ a₀) (hβ : (∫⁻ r in Ioo a c, B r) ≤ b₀)
    (h : ∀ᵐ r ∂volume.restrict (Ioo a c),
      L ≤ B r * (C * ENNReal.ofReal r ^ u) ^ m * A r ^ ν) :
    (∫⁻ r in Ioo a c, ENNReal.ofReal r ^ (-(u*m / (1+ν)))) ≤
      (L⁻¹ * C ^ m) ^ (1/(1+ν)) * (b₀ ^ (1/(1+ν)) * a₀ ^ (ν/(1+ν))) := by
  have ht : 0 ≤ 1 / (1+ν) := by positivity
  have ht' : 0 ≤ ν / (1+ν) := by positivity
  have he : 1 / (1+ν) + ν / (1+ν) = 1 := by
    rw [← add_div, div_self (by positivity : 1+ν ≠ 0)]
  have hmeas := (hB.pow_const (1/(1+ν))).mul (hA.pow_const (ν/(1+ν)))
  refine le_trans ?_ ((lintegral_const_mul'' ((L⁻¹ * C ^ m) ^ (1/(1+ν))) hmeas).le.trans ?_)
  · refine lintegral_mono_ae ?_
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with r hr hr'
    exact radius_pointwise hL hL' (ENNReal.ofReal_pos.mpr (ha.trans_lt hr'.1)).ne'
      ENNReal.ofReal_ne_top hm hn hr
  · exact mul_le_mul_right
      ((ENNReal.lintegral_mul_norm_pow_le hB hA ht ht' he).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hβ ht) (ENNReal.rpow_le_rpow hα ht'))) _

end Elastic
