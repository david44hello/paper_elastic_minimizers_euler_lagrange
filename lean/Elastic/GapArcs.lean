-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Holder

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- A level above which each function of integral at most C lives only on a
quarter of the space. The level depends on C and the total mass alone. -/
theorem markov_level {M C : ℝ≥0∞} (hM : M ≠ 0) (hM' : M ≠ ∞) (hC : C ≠ ∞) :
    ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ∞ ∧ C / K ≤ M / 4 := by
  have h4 : M / 4 ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hM, by norm_num⟩
  have h4' : M / 4 ≠ ∞ := ENNReal.div_ne_top hM' (by norm_num)
  have hC1 : C + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hC, ENNReal.one_ne_top⟩
  refine ⟨(C + 1) / (M / 4), ENNReal.div_ne_zero.mpr ⟨by simp, h4'⟩,
    ENNReal.div_ne_top hC1 h4, ?_⟩
  refine ENNReal.div_le_of_le_mul ?_
  rw [ENNReal.mul_div_cancel h4 h4']
  exact le_self_add

/-- The width factor (2e)^s, times any finite constant, falls below any
positive threshold for small e. -/
theorem small_width {M δ : ℝ≥0∞} {s : ℝ} (hs : 0 < s) (hM : M ≠ ∞) (hδ : δ ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      M * ENNReal.ofReal (2 * e) ^ s < δ := by
  have hcont : Continuous fun e : ℝ => M * ENNReal.ofReal (2 * e) ^ s :=
    (ENNReal.continuous_const_mul hM).comp
      ((ENNReal.continuous_rpow_const).comp
        (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  have h0 : M * ENNReal.ofReal (2 * (0 : ℝ)) ^ s < δ := by
    simpa [ENNReal.zero_rpow_of_pos hs] using pos_iff_ne_zero.mpr hδ
  obtain ⟨ε₀, hε, h⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (gt_mem_nhds h0))
  refine ⟨ε₀, hε, fun e he he' => h ?_⟩
  rwa [Real.dist_eq, sub_zero, abs_of_pos he]

section Abstract

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- At least half of all fibres are shorter than c once e is small. The
threshold depends on the total mass, C, c, q and s, but not on G, A and B. -/
theorem half_short [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ∞)
    {c q s : ℝ} (hc : 0 < c) (hq : 1 < q) (hs : 0 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∀ G A B : X → ℝ≥0∞, AEMeasurable A μ → AEMeasurable B μ →
        (∫⁻ u, A u ∂μ) ≤ C → (∫⁻ u, B u ∂μ) ≤ C →
        (∀ᵐ u ∂μ, G u ^ (1 + s + (1 + s) / (q - 1)) ≤
          B u * ENNReal.ofReal (2 * e) ^ s * A u ^ ((1 + s) / (q - 1))) →
        μ univ / 2 ≤ μ {u | G u < ENNReal.ofReal c} := by
  have hq' : 0 < q - 1 := by linarith
  have hν : 0 ≤ (1 + s) / (q - 1) := by positivity
  have hT : 0 < 1 + s + (1 + s) / (q - 1) := by positivity
  obtain ⟨K, hK, hK', hCK⟩ := markov_level hμ (measure_ne_top μ univ) hC
  have hKK : K * K ^ ((1 + s) / (q - 1)) ≠ ∞ :=
    ENNReal.mul_ne_top hK' (ENNReal.rpow_ne_top_of_nonneg hν hK')
  have hδ : ENNReal.ofReal c ^ (1 + s + (1 + s) / (q - 1)) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top).ne'
  obtain ⟨ε₀, hε, hsmall⟩ := small_width hs hKK hδ
  refine ⟨ε₀, hε, fun e he he' G A B hA hB hAC hBC h => ?_⟩
  have hA4 : μ {u | K ≤ A u} ≤ μ univ / 4 :=
    (meas_ge_le_lintegral_div hA hK hK').trans ((ENNReal.div_le_div_right hAC K).trans hCK)
  have hB4 : μ {u | K ≤ B u} ≤ μ univ / 4 :=
    (meas_ge_le_lintegral_div hB hK hK').trans ((ENNReal.div_le_div_right hBC K).trans hCK)
  have hcover : ∀ᵐ u ∂μ, u ∈ (univ : Set X) →
      u ∈ {u | G u < ENNReal.ofReal c} ∪ ({u | K ≤ A u} ∪ {u | K ≤ B u}) := by
    filter_upwards [h] with u hu _
    by_cases hAu : K ≤ A u
    · exact Or.inr (Or.inl hAu)
    by_cases hBu : K ≤ B u
    · exact Or.inr (Or.inr hBu)
    refine Or.inl ((ENNReal.rpow_lt_rpow_iff hT).mp ?_)
    calc
      _ ≤ B u * ENNReal.ofReal (2 * e) ^ s * A u ^ ((1 + s) / (q - 1)) := hu
      _ ≤ K * ENNReal.ofReal (2 * e) ^ s * K ^ ((1 + s) / (q - 1)) := by
          gcongr
          · exact (not_le.mp hBu).le
          · exact (not_le.mp hAu).le
      _ = K * K ^ ((1 + s) / (q - 1)) * ENNReal.ofReal (2 * e) ^ s := by ac_rfl
      _ < _ := hsmall e he he'
  have hquarter : μ univ / 4 + μ univ / 4 = μ univ / 2 := by
    rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
  have hhalf : μ univ / 2 ≠ ∞ := ENNReal.div_ne_top (measure_ne_top μ univ) (by norm_num)
  have htotal : μ univ / 2 + μ univ / 2 ≤
      μ {u | G u < ENNReal.ofReal c} + μ univ / 2 := by
    calc
      _ = μ univ := ENNReal.add_halves _
      _ ≤ μ ({u | G u < ENNReal.ofReal c} ∪ ({u | K ≤ A u} ∪ {u | K ≤ B u})) :=
          measure_mono_ae hcover
      _ ≤ μ {u | G u < ENNReal.ofReal c} + (μ {u | K ≤ A u} + μ {u | K ≤ B u}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ μ {u | G u < ENNReal.ofReal c} + (μ univ / 4 + μ univ / 4) := by gcongr
      _ = _ := by rw [hquarter]
  exact (ENNReal.add_le_add_iff_right hhalf).mp htotal

/-- The fibre inequality in the form used below, with total mass on the left.
In the application the integral of d/J is at most 2e on almost every gap fibre in the rectangle. -/
theorem gap_fiber {d J : X → ℝ≥0∞} (hd : AEMeasurable d μ) (hJ : AEMeasurable J μ)
    (hpos : ∀ᵐ x ∂μ, d x ≠ 0 ∧ d x ≠ ∞ ∧ J x ≠ 0 ∧ J x ≠ ∞)
    {q s e : ℝ} (hq : 1 < q) (hs : 0 < s)
    (hwidth : (∫⁻ x, d x / J x ∂μ) ≤ ENNReal.ofReal (2 * e)) :
    μ univ ^ (1 + s + (1 + s) / (q - 1)) ≤
      (∫⁻ x, d x ^ (-s) * J x ^ (-1 : ℝ) ∂μ) * ENNReal.ofReal (2 * e) ^ s *
        (∫⁻ x, J x ^ (q - 1) ∂μ) ^ ((1 + s) / (q - 1)) := by
  have hq' : 0 < q - 1 := by linarith
  refine (fiber_bound hd hJ hpos (τ := 1) hs.le (by positivity)
    (mul_div_cancel₀ (1 + s) hq'.ne')).trans ?_
  gcongr

end Abstract

/-- A measurable planar set of positive area has sections of positive length
over a measurable set of positive length. -/
theorem positive_sections {P : Set (ℝ × ℝ)} (hP : MeasurableSet P) (hpos : 0 < volume P) :
    ∃ T : Set ℝ, MeasurableSet T ∧ 0 < volume T ∧
      ∀ t ∈ T, 0 < volume {r : ℝ | (t, r) ∈ P} := by
  refine ⟨{t | 0 < volume (Prod.mk t ⁻¹' P)},
    measurableSet_lt measurable_const (measurable_measure_prodMk_left hP), ?_,
    fun t ht => ht⟩
  refine pos_iff_ne_zero.mpr fun h0 => hpos.ne' ?_
  rw [Measure.volume_eq_prod, Measure.measure_prod_null hP]
  have hae : ∀ᵐ t : ℝ, ¬ 0 < volume (Prod.mk t ⁻¹' P) := by
    rw [ae_iff]
    simpa only [not_not] using h0
  filter_upwards [hae] with t ht
  exact nonpos_iff_eq_zero.mp (not_lt.mp ht)

/-- Short arcs over the gap. For small e at least half of the parameters in Q
belong to fibres shorter than c; the threshold is chosen before G, A and B. -/
theorem short_arcs {Q : Set (ℝ × ℝ)} (hQ : volume Q ≠ 0) (hQ' : volume Q ≠ ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {c q s : ℝ} (hc : 0 < c) (hq : 1 < q) (hs : 0 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∀ G A B : ℝ × ℝ → ℝ≥0∞, AEMeasurable G (volume.restrict Q) →
        AEMeasurable A (volume.restrict Q) → AEMeasurable B (volume.restrict Q) →
        (∫⁻ u in Q, A u) ≤ C → (∫⁻ u in Q, B u) ≤ C →
        (∀ᵐ u ∂volume.restrict Q, G u ^ (1 + s + (1 + s) / (q - 1)) ≤
          B u * ENNReal.ofReal (2 * e) ^ s * A u ^ ((1 + s) / (q - 1))) →
        volume Q / 2 ≤ volume.restrict Q {u | G u < ENNReal.ofReal c} ∧
          0 < volume.restrict Q {u | G u < ENNReal.ofReal c} := by
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hQ'.lt_top⟩
  have hμ : (volume.restrict Q) univ ≠ 0 := by rwa [Measure.restrict_apply_univ]
  obtain ⟨ε₀, hε, h⟩ := half_short (μ := volume.restrict Q) hμ hC hc hq hs
  refine ⟨ε₀, hε, fun e he he' G A B _ hA hB hAC hBC hG => ?_⟩
  have hhalf := h e he he' G A B hA hB hAC hBC hG
  rw [Measure.restrict_apply_univ] at hhalf
  exact ⟨hhalf, (ENNReal.half_pos hQ).trans_le hhalf⟩

/-- The selection used for the pinch point: a measurable set P of parameters
with short fibres, a measurable set T of heights of positive length, and over
every height in T a set of radii of positive length, in particular one radius. -/
theorem short_arcs_selection {Q : Set (ℝ × ℝ)} (hQm : MeasurableSet Q)
    (hQ : volume Q ≠ 0) (hQ' : volume Q ≠ ∞)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {c q s : ℝ} (hc : 0 < c) (hq : 1 < q) (hs : 0 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ e : ℝ, 0 < e → e < ε₀ →
      ∀ G A B : ℝ × ℝ → ℝ≥0∞, AEMeasurable G (volume.restrict Q) →
        AEMeasurable A (volume.restrict Q) → AEMeasurable B (volume.restrict Q) →
        (∫⁻ u in Q, A u) ≤ C → (∫⁻ u in Q, B u) ≤ C →
        (∀ᵐ u ∂volume.restrict Q, G u ^ (1 + s + (1 + s) / (q - 1)) ≤
          B u * ENNReal.ofReal (2 * e) ^ s * A u ^ ((1 + s) / (q - 1))) →
        ∃ P : Set (ℝ × ℝ), MeasurableSet P ∧ P ⊆ Q ∧ volume Q / 2 ≤ volume P ∧
          0 < volume P ∧ (∀ u ∈ P, G u < ENNReal.ofReal c) ∧
          ∃ T : Set ℝ, MeasurableSet T ∧ 0 < volume T ∧
            (∀ t ∈ T, 0 < volume {r : ℝ | (t, r) ∈ P}) ∧
            ∀ t ∈ T, ∃ r : ℝ, (t, r) ∈ P := by
  obtain ⟨ε₀, hε, h⟩ := short_arcs hQ hQ' hC hc hq hs
  refine ⟨ε₀, hε, fun e he he' G A B hGm hA hB hAC hBC hG => ?_⟩
  obtain ⟨hhalf, hpos⟩ := h e he he' G A B hGm hA hB hAC hBC hG
  have hnull : NullMeasurableSet {u | G u < ENNReal.ofReal c} (volume.restrict Q) :=
    nullMeasurableSet_lt hGm aemeasurable_const
  obtain ⟨S, hSG, hSm, hSae⟩ := hnull.exists_measurable_subset_ae_eq
  have hvol : volume (S ∩ Q) = volume.restrict Q {u | G u < ENNReal.ofReal c} := by
    rw [← Measure.restrict_apply hSm, measure_congr hSae]
  have hPm : MeasurableSet (S ∩ Q) := hSm.inter hQm
  have hPpos : 0 < volume (S ∩ Q) := hvol ▸ hpos
  obtain ⟨T, hTm, hTpos, hT⟩ := positive_sections hPm hPpos
  refine ⟨S ∩ Q, hPm, inter_subset_right, hvol ▸ hhalf, hPpos, fun u hu => hSG hu.1,
    T, hTm, hTpos, hT, fun t ht => ?_⟩
  exact nonempty_of_measure_ne_zero (hT t ht).ne'

end Elastic
