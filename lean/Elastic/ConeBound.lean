-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Cone

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic.Cone

/-- A test function is bounded. -/
theorem test_bound {φ : V → ℝ} (hφ : test (ball 0 1) φ) :
    ∃ K : ℝ, 0 < K ∧ ∀ v, |φ v| ≤ K := by
  obtain ⟨K, hK⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  exact ⟨max K 1, lt_max_of_lt_right one_pos, fun v => (hK v).trans (le_max_left _ _)⟩

theorem test_zero {φ : V → ℝ} (hφ : test (ball 0 1) φ) {v : V}
    (hv : v ∉ ball (0 : V) 1) : φ v = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hv (hφ.2.2 h)

/-- Each entry is bounded by the Frobenius norm. -/
theorem entry_le (A : Mat 3) (i j : Fin 3) : |A i j| ≤ ‖A‖ := by
  have hrow : ‖A i j‖ ^ (2 : ℝ) ≤ ∑ l, ‖A i l‖ ^ (2 : ℝ) :=
    Finset.single_le_sum (f := fun l => ‖A i l‖ ^ (2 : ℝ))
      (fun l _ => by positivity) (Finset.mem_univ j)
  have hall : (∑ l, ‖A i l‖ ^ (2 : ℝ)) ≤ ∑ k, ∑ l, ‖A k l‖ ^ (2 : ℝ) :=
    Finset.single_le_sum (f := fun k => ∑ l, ‖A k l‖ ^ (2 : ℝ))
      (fun k _ => by positivity) (Finset.mem_univ i)
  rw [Matrix.frobenius_norm_def, ← Real.norm_eq_abs]
  calc ‖A i j‖ = (‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (hrow.trans hall) (by norm_num)

/-- The coordinates of a vector are bounded by its norm. -/
theorem coord_le (w : V) (j : Fin 3) : |w j| ≤ ‖w‖ := by
  simpa using PiLp.norm_apply_le w j

theorem step_eq (x c : V) (r t : ℝ) (v : V) :
    step x c r t v = (x + t • (c - x)) + (t * r) • v := by
  simp only [step, smul_add, smul_smul, add_assoc]

/-- The averaging ball stays in the large ball by convexity. -/
theorem step_mem {R r t : ℝ} {x c v : V} (hx : x ∈ closedBall (0 : V) R)
    (hc : closedBall c r ⊆ closedBall (0 : V) R) (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1)
    (hv : v ∈ ball (0 : V) 1) : step x c r t v ∈ closedBall (0 : V) R := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have hw : c + r • v ∈ closedBall (0 : V) R := by
    apply hc
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  have h := (convex_closedBall (0 : V) R).add_smul_sub_mem hx hw ⟨ht.le, ht1⟩
  have he : step x c r t v = x + t • (c + r • v - x) := by
    simp only [step]
    congr 2
    abel
  rwa [he]

theorem speed_le {r : ℝ} {x c v : V} (hx : dist x c ≤ 4 * r) (hr : 0 < r)
    (hv : v ∈ ball (0 : V) 1) : ‖(c - x) + r • v‖ ≤ 5 * r := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have h1 : ‖c - x‖ ≤ 4 * r := by rwa [← dist_eq_norm, dist_comm]
  have h2 : ‖r • v‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  linarith [norm_add_le (c - x) (r • v)]

/-- The step map as an affine homeomorphism. -/
def stepHomeo (x c : V) (r t : ℝ) (h : t * r ≠ 0) : V ≃ₜ V :=
  (Homeomorph.smulOfNeZero (t * r) h).trans (Homeomorph.addLeft (x + t • (c - x)))

theorem stepHomeo_coe (x c : V) (r t : ℝ) (h : t * r ≠ 0) :
    ⇑(stepHomeo x c r t h) = step x c r t := by
  funext v
  rw [step_eq]
  rfl

theorem map_step (x c : V) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Measure.map (step x c r t) volume =
      ENNReal.ofReal (((t * r) ^ 3)⁻¹) • (volume : Measure V) := by
  have hs : 0 < t * r := mul_pos ht hr
  have he : step x c r t =
      (fun y => (x + t • (c - x)) + y) ∘ (fun v : V => (t * r) • v) := by
    funext v
    exact step_eq x c r t v
  rw [he, ← Measure.map_map (measurable_const_add _) (measurable_const_smul _),
    Measure.map_addHaar_smul volume hs.ne',
    Measure.map_smul, map_add_left_eq_self]
  · congr 2
    rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  · exact (measurable_const_add _).aemeasurable

/-- Change of variables for the averaging ball. -/
theorem lintegral_step (f : V → ℝ≥0∞) {R r t : ℝ} {x c : V} (hr : 0 < r) (ht : 0 < t)
    (hmem : ∀ v ∈ ball (0 : V) 1, step x c r t v ∈ closedBall (0 : V) R) :
    ∫⁻ v in ball (0 : V) 1, f (step x c r t v) ≤
      ENNReal.ofReal (((t * r) ^ 3)⁻¹) * ∫⁻ y in closedBall (0 : V) R, f y := by
  have hs : t * r ≠ 0 := (mul_pos ht hr).ne'
  have hemb : MeasurableEmbedding (step x c r t) := by
    rw [← stepHomeo_coe x c r t hs]
    exact (stepHomeo x c r t hs).measurableEmbedding
  calc ∫⁻ v in ball (0 : V) 1, f (step x c r t v)
      = ∫⁻ v, (ball (0 : V) 1).indicator (fun v => f (step x c r t v)) v :=
        (lintegral_indicator measurableSet_ball _).symm
    _ ≤ ∫⁻ v, (closedBall (0 : V) R).indicator f (step x c r t v) := by
        apply lintegral_mono
        intro v
        by_cases hv : v ∈ ball (0 : V) 1
        · simp only [indicator_of_mem hv, indicator_of_mem (hmem v hv), le_refl]
        · simp only [indicator_of_notMem hv, zero_le]
    _ = ∫⁻ y, (closedBall (0 : V) R).indicator f y ∂(Measure.map (step x c r t) volume) :=
        (hemb.lintegral_map _).symm
    _ = _ := by
        rw [map_step x c hr ht, lintegral_smul_measure,
          lintegral_indicator measurableSet_closedBall, smul_eq_mul]

theorem aemeasurable_step {G : V → Mat 3} (hG : AEStronglyMeasurable G volume)
    (x c : V) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    AEMeasurable (fun v => ENNReal.ofReal ‖G (step x c r t v)‖) volume := by
  have hs : t * r ≠ 0 := (mul_pos ht hr).ne'
  have hmeas : Measurable (step x c r t) := by
    rw [← stepHomeo_coe x c r t hs]
    exact (stepHomeo x c r t hs).measurable
  have h : AEMeasurable (fun y => ENNReal.ofReal ‖G y‖) (Measure.map (step x c r t) volume) := by
    rw [map_step x c hr ht]
    exact hG.norm.aemeasurable.ennreal_ofReal.smul_measure _
  exact h.comp_measurable hmeas

/-- Hölder's inequality on the unit ball followed by the change of variables. -/
theorem holder_step {G : V → Mat 3} (hG : AEStronglyMeasurable G volume)
    {p : ℝ} (hp : 1 < p) {R r t : ℝ} {x c : V} (hr : 0 < r) (ht : 0 < t)
    (hmem : ∀ v ∈ ball (0 : V) 1, step x c r t v ∈ closedBall (0 : V) R) :
    ∫⁻ v in ball (0 : V) 1, ENNReal.ofReal ‖G (step x c r t v)‖ ≤
      (ENNReal.ofReal (((t * r) ^ 3)⁻¹) *
          ∫⁻ y in closedBall (0 : V) R, ENNReal.ofReal (‖G y‖ ^ p)) ^ (1 / p) *
        volume (ball (0 : V) 1) ^ (1 / p.conjExponent) := by
  have hp0 : 0 < p := one_pos.trans hp
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : V) 1)) hpq
    (aemeasurable_step hG x c hr ht).restrict (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul,
    Measure.restrict_apply_univ] at h
  refine h.trans (mul_le_mul_left ?_ _)
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have he : ∀ v, ENNReal.ofReal ‖G (step x c r t v)‖ ^ p =
      (fun y => ENNReal.ofReal (‖G y‖ ^ p)) (step x c r t v) := fun v =>
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le
  simp only [he]
  exact lintegral_step (fun y => ENNReal.ofReal (‖G y‖ ^ p)) hr ht hmem

/-- The pointwise bound for the integrand of the velocity. -/
theorem integrand_le {φ : V → ℝ} (hφ : test (ball 0 1) φ) {K : ℝ} (hK : 0 < K)
    (hbd : ∀ v, |φ v| ≤ K) (G : V → Mat 3) (i : Fin 3) {x c : V} {r t : ℝ}
    (hx : dist x c ≤ 4 * r) (hr : 0 < r) (v : V) :
    ‖φ v * ∑ j, G (step x c r t v) i j * ((c - x) + r • v) j‖ₑ ≤
      (ball (0 : V) 1).indicator
        (fun v => ENNReal.ofReal (15 * K * r) * ENNReal.ofReal ‖G (step x c r t v)‖) v := by
  by_cases hv : v ∈ ball (0 : V) 1
  · rw [indicator_of_mem hv, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have hsum : |∑ j, G (step x c r t v) i j * ((c - x) + r • v) j| ≤
        3 * (‖G (step x c r t v)‖ * (5 * r)) := by
      calc _ ≤ ∑ j, |G (step x c r t v) i j * ((c - x) + r • v) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, ‖G (step x c r t v)‖ * (5 * r) := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul (entry_le _ i j) ((coord_le _ j).trans (speed_le hx hr hv))
              (abs_nonneg _) (norm_nonneg _)
        _ = _ := by simp
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ K * (3 * (‖G (step x c r t v)‖ * (5 * r))) :=
          mul_le_mul (hbd v) hsum (abs_nonneg _) hK.le
      _ = _ := by ring
  · rw [indicator_of_notMem hv, test_zero hφ hv]
    simp

/-- The powers of r and t after the change of variables. -/
theorem scale_eq {p r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    r * (((t * r) ^ 3)⁻¹) ^ (1 / p) = r ^ (1 - 3 / p) * t ^ (-(3 / p)) := by
  have hs : 0 < t * r := mul_pos ht hr
  have h : (((t * r) ^ 3)⁻¹) ^ (1 / p) = t ^ (-(3 / p)) * r ^ (-(3 / p)) := by
    rw [← Real.mul_rpow ht.le hr.le, ← Real.rpow_natCast, ← Real.rpow_neg hs.le,
      ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  rw [h, sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  ring

set_option linter.unusedVariables false in
/-- The scaled velocity bound, uniform over fields with gradient energy at most M. -/
theorem velocity_bound {φ : V → ℝ} (hφ : test (ball 0 1) φ) {p : ℝ} (hp : 3 < p)
    {R : ℝ} (hR : 0 < R) {M : ℝ≥0∞} (hM : M < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y, globalField p Y → gradientEnergy (closedBall 0 R) p Y ≤ M →
      ∀ (i : Fin 3) (x c : V) (r t : ℝ), x ∈ closedBall 0 R →
      dist x c ≤ 4*r → closedBall c r ⊆ closedBall (0 : V) R → 0 < r → 0 < t → t ≤ 1 →
      |velocity φ (fun v j => Y.grad v i j) x c r t| ≤
        C * r ^ (1-3/p) * t ^ (-(3/p)) := by
  obtain ⟨K, hK, hbd⟩ := test_bound hφ
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  set B : ℝ≥0∞ := M ^ (1 / p) * volume (ball (0 : V) 1) ^ (1 / p.conjExponent) with hB
  have hBtop : B ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hM.ne
    · exact ENNReal.rpow_ne_top_of_nonneg
        (one_div_nonneg.2 (Real.HolderConjugate.conjExponent hp1).symm.nonneg)
        measure_ball_lt_top.ne
  refine ⟨15 * K * (B.toReal + 1), by positivity, ?_⟩
  intro Y hY hE i x c r t hx hxc hc hr ht ht1
  have hmem : ∀ v ∈ ball (0 : V) 1, step x c r t v ∈ closedBall (0 : V) R :=
    fun v hv => step_mem hx hc hr ht ht1 hv
  have hH := holder_step hY.2.2.1 hp1 hr ht hmem
  set s : ℝ := (((t * r) ^ 3)⁻¹) ^ (1 / p) with hs
  have hs0 : 0 ≤ s := by positivity
  have hH2 : ∫⁻ v in ball (0 : V) 1, ENNReal.ofReal ‖Y.grad (step x c r t v)‖ ≤
      ENNReal.ofReal s * B := by
    refine hH.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hB, mul_assoc]
    gcongr
    exact hE
  have hV : ‖velocity φ (fun v j => Y.grad v i j) x c r t‖ₑ ≤
      ENNReal.ofReal (15 * K * r) * (ENNReal.ofReal s * B) := by
    calc _ ≤ ∫⁻ v, ‖φ v * ∑ j, Y.grad (step x c r t v) i j * ((c - x) + r • v) j‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ v, (ball (0 : V) 1).indicator (fun v => ENNReal.ofReal (15 * K * r) *
            ENNReal.ofReal ‖Y.grad (step x c r t v)‖) v :=
          lintegral_mono (integrand_le hφ hK hbd Y.grad i hxc hr)
      _ = ENNReal.ofReal (15 * K * r) *
            ∫⁻ v in ball (0 : V) 1, ENNReal.ofReal ‖Y.grad (step x c r t v)‖ := by
          rw [lintegral_indicator measurableSet_ball,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by gcongr
  have hreal : |velocity φ (fun v j => Y.grad v i j) x c r t| ≤
      15 * K * r * (s * B.toReal) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop)) hV
    rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hs0] at h
  calc _ ≤ 15 * K * r * (s * B.toReal) := hreal
    _ ≤ 15 * K * r * (s * (B.toReal + 1)) := by
        gcongr
        linarith
    _ = 15 * K * (B.toReal + 1) * (r * s) := by ring
    _ = _ := by rw [hs, scale_eq hr ht]; ring

end Elastic.Cone
