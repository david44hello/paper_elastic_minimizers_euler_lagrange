-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- A bounded continuous function is an affine image of a continuous function
with values in `[0,1]`. -/
theorem exists_unit_test (f : BoundedContinuousFunction ℝ ℝ) :
    ∃ (a : ℝ) (u : ℝ → ℝ), Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, u x ≤ 1) ∧
      ∀ x, f x = a * (2 * u x - 1) := by
  have hpos : 0 < ‖f‖ + 1 := by positivity
  have hbound : ∀ x, |f x| ≤ ‖f‖ + 1 := fun x =>
    (f.norm_coe_le_norm x).trans (by linarith)
  refine ⟨‖f‖ + 1, fun x => (f x / (‖f‖ + 1) + 1) / 2, ?_, ?_, ?_, ?_⟩
  · exact ((f.continuous.div_const _).add continuous_const).div_const _
  · intro x
    have hlow : -1 ≤ f x / (‖f‖ + 1) := by
      rw [le_div_iff₀ hpos]
      linarith [(abs_le.mp (hbound x)).1]
    show 0 ≤ (f x / (‖f‖ + 1) + 1) / 2
    linarith
  · intro x
    have hhigh : f x / (‖f‖ + 1) ≤ 1 := by
      rw [div_le_one hpos]
      exact (abs_le.mp (hbound x)).2
    show (f x / (‖f‖ + 1) + 1) / 2 ≤ 1
    linarith
  · intro x
    show f x = (‖f‖ + 1) * (2 * ((f x / (‖f‖ + 1) + 1) / 2) - 1)
    field_simp
    ring

/-- A product of two continuous functions of the coordinates with values in `[0,1]`
is integrable for a finite measure. -/
theorem integrable_product_test (μ : Measure (Space 2)) [IsFiniteMeasure μ]
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hu1 : ∀ x, u x ≤ 1) (hv1 : ∀ x, v x ≤ 1) :
    Integrable (fun z : Space 2 => u (z 0) * v (z 1)) μ := by
  have hcont : Continuous fun z : Space 2 => u (z 0) * v (z 1) := by fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hu0 _) (hv0 _))]
  calc u (z 0) * v (z 1) ≤ 1 * 1 :=
        mul_le_mul (hu1 _) (hv1 _) (hv0 _) zero_le_one
    _ = 1 := one_mul 1

/-- Linearity of the integral for the combination that occurs in the product of two
affine images. -/
theorem integral_four_terms (μ : Measure (Space 2)) {F G H K : Space 2 → ℝ}
    (hF : Integrable F μ) (hG : Integrable G μ) (hH : Integrable H μ) (hK : Integrable K μ)
    (c : ℝ) :
    (∫ z, c * (4 * F z - 2 * G z - 2 * H z + K z) ∂μ) =
      c * (4 * (∫ z, F z ∂μ) - 2 * (∫ z, G z ∂μ) - 2 * (∫ z, H z ∂μ) + ∫ z, K z ∂μ) := by
  have hFG : Integrable (fun z => 4 * F z - 2 * G z) μ := (hF.const_mul 4).sub (hG.const_mul 2)
  have hFGH : Integrable (fun z => 4 * F z - 2 * G z - 2 * H z) μ := hFG.sub (hH.const_mul 2)
  rw [integral_const_mul, integral_add hFGH hK, integral_sub hFG (hH.const_mul 2),
    integral_sub (hF.const_mul 4) (hG.const_mul 2), integral_const_mul, integral_const_mul,
    integral_const_mul]

/-- The integral of a product of two affine images of unit tests is a combination of
integrals of products of unit tests. -/
theorem integral_affine_product (μ : Measure (Space 2)) [IsFiniteMeasure μ]
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ x, 0 ≤ v x) (hu1 : ∀ x, u x ≤ 1) (hv1 : ∀ x, v x ≤ 1)
    (a b : ℝ) :
    (∫ z : Space 2, a * (2 * u (z 0) - 1) * (b * (2 * v (z 1) - 1)) ∂μ) =
      a * b * (4 * (∫ z : Space 2, u (z 0) * v (z 1) ∂μ)
        - 2 * (∫ z : Space 2, u (z 0) * (fun _ : ℝ => (1 : ℝ)) (z 1) ∂μ)
        - 2 * (∫ z : Space 2, (fun _ : ℝ => (1 : ℝ)) (z 0) * v (z 1) ∂μ)
        + ∫ z : Space 2, (fun _ : ℝ => (1 : ℝ)) (z 0) * (fun _ : ℝ => (1 : ℝ)) (z 1) ∂μ) := by
  have hone : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have huv := integrable_product_test μ hu hv hu0 hv0 hu1 hv1
  have hu' := integrable_product_test μ hu hone hu0 (fun _ => zero_le_one) hu1 (fun _ => le_rfl)
  have hv' := integrable_product_test μ hone hv (fun _ => zero_le_one) hv0 (fun _ => le_rfl) hv1
  have h1 := integrable_product_test μ hone hone (fun _ => zero_le_one) (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun _ => le_rfl)
  rw [← integral_four_terms μ huv hu' hv' h1]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show a * (2 * u (z 0) - 1) * (b * (2 * v (z 1) - 1)) =
    a * b * (4 * (u (z 0) * v (z 1)) - 2 * (u (z 0) * 1) - 2 * (1 * v (z 1)) + 1 * 1)
  ring

/-- The coordinate identification of the Euclidean plane with `ℝ × ℝ`. -/
def planeEquiv : Space 2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem planeEquiv_apply (z : Space 2) : planeEquiv z = (z 0, z 1) := rfl

/-- Two finite measures on the plane agree when they agree on every product of two
continuous functions of the coordinates with values in `[0,1]`. -/
theorem measure_eq_of_product_tests {μ ν : Measure (Space 2)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → (∀ x, f x ≤ 1) → (∀ x, g x ≤ 1) →
      (∫ z, f (z 0) * g (z 1) ∂μ) = ∫ z, f (z 0) * g (z 1) ∂ν) :
    μ = ν := by
  rw [← planeEquiv.map_measurableEquiv_injective.eq_iff]
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
  rw [integral_map_equiv, integral_map_equiv]
  simp only [planeEquiv_apply]
  obtain ⟨a, u, hu, hu0, hu1, hfu⟩ := exists_unit_test f
  obtain ⟨b, v, hv, hv0, hv1, hgv⟩ := exists_unit_test g
  have hone : Continuous fun _ : ℝ => (1 : ℝ) := continuous_const
  have h0 : ∀ _ : ℝ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have h1 : ∀ _ : ℝ, (1 : ℝ) ≤ 1 := fun _ => le_rfl
  simp only [hfu, hgv]
  rw [integral_affine_product μ hu hv hu0 hv0 hu1 hv1,
    integral_affine_product ν hu hv hu0 hv0 hu1 hv1,
    h u v hu hv hu0 hv0 hu1 hv1, h u _ hu hone hu0 h0 hu1 h1,
    h _ v hone hv h0 hv0 h1 hv1, h _ _ hone hone h0 h0 h1 h1]

end Elastic
