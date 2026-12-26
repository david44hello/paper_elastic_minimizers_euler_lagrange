-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Pasting
public import Elastic.Assembly

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

variable {U : Set (Space 3)} {y Y : Field 3}

theorem scalar_integrable (hy : sobolev U 1 y) (i j : Fin 3) :
    IntegrableOn (fun x => y.val x i) U ∧ IntegrableOn (fun x => y.grad x i j) U := by
  have hv := hy.1
  have hg := hy.2.1
  rw [ENNReal.ofReal_one] at hv hg
  exact ⟨(EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).integrable_comp
    (memLp_one_iff_integrable.mp hv), (entryCLM i j).integrable_comp
    (memLp_one_iff_integrable.mp hg)⟩

theorem test_products (hy : sobolev U 1 y) (i j : Fin 3)
    {φ : Space 3 → ℝ} (hφ : test univ φ) :
    IntegrableOn (fun x => y.val x i * fderiv ℝ φ x (basisVec j)) U ∧
      IntegrableOn (fun x => y.grad x i j * φ x) U := by
  obtain ⟨hv,hg⟩ := scalar_integrable hy i j
  have hφ' : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ⟨hv.mul_of_top_left (hφ'.memLp_top_of_hasCompactSupport
    (hφ.2.1.fderiv_apply ℝ (basisVec j)) _), hg.mul_of_top_left
    (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 _)⟩

theorem weak_sub (hy : sobolev U 1 y) (hY : sobolev U 1 Y) (i j : Fin 3) :
    weakPartial U (fun x => y.val x i - Y.val x i)
      (fun x => y.grad x i j - Y.grad x i j) j := by
  intro φ hφ
  have hφ' : test univ φ := ⟨hφ.1,hφ.2.1,subset_univ _⟩
  obtain ⟨ha,hb⟩ := test_products hy i j hφ'
  obtain ⟨ha',hb'⟩ := test_products hY i j hφ'
  simp_rw [sub_mul]
  rw [integral_sub ha ha', integral_sub hb hb', hy.2.2 φ hφ i j, hY.2.2 φ hφ i j]
  ring

theorem grad_integrable_compact {p : ℝ} (hp : 3 < p) (hY : globalField p Y)
    (K : Set (Space 3)) (hc : IsCompact K) (i j : Fin 3) :
    IntegrableOn (fun x => Y.grad x i j) K := by
  have hmi := memLp_of_bound_power (by linarith : 0 < p)
    (hY.2.2.1.restrict (s := K)) (hY.2.2.2.1 K hc)
  have h1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p)
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (entryCLM i j).integrable_comp (hmi.integrable h1)

theorem gradient_pasting : pastingIdentity := by
  intro p hp Y hY U ho hb hYU y hc hy he φ hφ i j
  let u := fun x => y.val x i - Y.val x i
  let g := fun x => y.grad x i j - Y.grad x i j
  have huc : ContinuousOn u (closure U) :=
    ((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp_continuousOn hc).sub
      (((EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp hY.1).continuousOn)
  have hu0 : EqOn u 0 (frontier U) := fun _ hx => by simp [u,he hx]
  obtain ⟨hu,hg⟩ := scalar_integrable hy i j
  obtain ⟨hu',hg'⟩ := scalar_integrable hYU i j
  have hweak := weakPartial_indicator ho hb huc hu0 (weak_sub hy hYU i j)
    (hu.sub hu') (hg.sub hg')
  have h₁ := hweak φ hφ
  have h₂ := hY.2.1 φ hφ i j
  have heq (x : Space 3) : (paste U y Y).val x i = U.indicator u x + Y.val x i := by
    by_cases hx : x ∈ U
    · rw [← (paste_inside U y Y).1 hx, indicator_of_mem hx]
      exact (sub_add_cancel _ _).symm
    · rw [(paste_outside U y Y).1 hx,indicator_of_notMem hx,zero_add]
  have heq' (x : Space 3) : (paste U y Y).grad x i j = U.indicator g x + Y.grad x i j := by
    by_cases hx : x ∈ U
    · rw [← (paste_inside U y Y).2 hx, indicator_of_mem hx]
      exact (sub_add_cancel _ _).symm
    · rw [(paste_outside U y Y).2 hx,indicator_of_notMem hx,zero_add]
  have hφ' : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have huI : Integrable (U.indicator u) volume := (integrable_indicator_iff ho.measurableSet).mpr (hu.sub hu')
  have hgI : Integrable (U.indicator g) volume := (integrable_indicator_iff ho.measurableSet).mpr (hg.sub hg')
  have hcY : Continuous (fun x => Y.val x i) :=
    (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp hY.1
  have hl : Integrable (fun x => Y.val x i * fderiv ℝ φ x (basisVec j)) volume :=
    (hcY.mul hφ').integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ (basisVec j)).mul_left
  have hr : Integrable (fun x => Y.grad x i j * φ x) volume := by
    have ht : IntegrableOn (fun x => Y.grad x i j * φ x) (tsupport φ) :=
      (grad_integrable_compact hp hY _ hφ.2.1 i j).mul_of_top_left
        (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 _)
    exact ht.integrable_of_forall_notMem_eq_zero (fun _ hx => by
      rw [image_eq_zero_of_notMem_tsupport hx,mul_zero])
  have hl' : Integrable (fun x => (U.indicator u) x * fderiv ℝ φ x (basisVec j)) volume :=
    huI.mul_of_top_left (hφ'.memLp_top_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ (basisVec j)) _)
  have hr' : Integrable (fun x => (U.indicator g) x * φ x) volume :=
    hgI.mul_of_top_left (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 _)
  simp only [setIntegral_univ] at h₁ h₂ ⊢
  simp_rw [heq, heq',add_mul]
  rw [integral_add hl' hl, integral_add hr' hr, h₁, h₂]
  ring

/-- With weak pasting established, only the geometric construction
remains in addition to the three published analytic results and the uniform modulus. -/
theorem three_dimensional_reduction (ball : Published.ballSpace)
    (degree : Published.degreeSpace) (morrey : uniformModulus)
    (coarea : Published.coareaSpace) (make : construction) : mainTarget ∧ lavrentievTarget :=
  reduction_to_construction ball degree morrey coarea gradient_pasting make

end Elastic
