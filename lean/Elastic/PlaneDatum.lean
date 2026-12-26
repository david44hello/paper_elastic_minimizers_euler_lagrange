-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- Continuous linear functional extracting the `(i, j)` entry of a matrix equipped with the
Frobenius norm. -/
def entryCLM {n : ℕ} (i j : Fin n) : Mat n →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun A => by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

/-- At a differentiability point, the `(i, j)` entry of the Jacobian matrix coincides with the
directional derivative of the `i`-th component along the `j`-th standard basis vector. -/
private lemma jac_apply {n : ℕ} {f : Space n → Space n} {x : Space n}
    (hf : DifferentiableAt ℝ f x) (i j : Fin n) :
    jac f x i j = fderiv ℝ (fun y => f y i) x (basisVec j) := by
  have hcomp : HasFDerivAt (fun y => f y i) ((EuclideanSpace.proj i).comp (fderiv ℝ f x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt
  rw [jac, Matrix.of_apply, hcomp.fderiv]
  rfl

/-- The Jacobian matrix of a `C^1` vector field is continuous. -/
lemma continuous_jac {n : ℕ} {f : Space n → Space n} (hf : ContDiff ℝ 1 f) :
    Continuous (jac f) := by
  refine continuous_matrix fun i j => ?_
  exact
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-- Every `C^1` map on the whole space satisfies the weak gradient identity on any domain `U`,
obtained by extending compactly supported test integrals to the whole space and integrating by
parts. -/
lemma weakGradient_smoothField {n : ℕ} (U : Set (Space n)) {f : Space n → Space n}
    (hf : ContDiff ℝ 1 f) : weakGradient U (smoothField f) := by
  intro ψ hψ i j
  rcases hψ with ⟨hψ_diff, hψ_supp, hψ_sub⟩
  have hfi : ContDiff ℝ 1 (fun x => f x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf
  have hfi_diff : Differentiable ℝ (fun x => f x i) := hfi.differentiable one_ne_zero
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hψ1 : ContDiff ℝ 1 ψ := hψ_diff.of_le (by simp)
  have hψ_d : Differentiable ℝ ψ := hψ1.differentiable one_ne_zero
  have hψ'_cont : Continuous (fun x => fderiv ℝ ψ x (basisVec j)) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ'_supp : HasCompactSupport (fun x => fderiv ℝ ψ x (basisVec j)) :=
    hψ_supp.fderiv_apply ℝ (basisVec j)
  have hfi'_cont : Continuous (fun x => fderiv ℝ (fun y => f y i) x (basisVec j)) :=
    (hfi.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hlhs : (∫ x in U, f x i * fderiv ℝ ψ x (basisVec j)) =
      ∫ x, f x i * fderiv ℝ ψ x (basisVec j) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport (fun y => fderiv ℝ ψ y (basisVec j)) := fun hmem =>
      hx (hψ_sub (tsupport_fderiv_apply_subset ℝ (basisVec j) hmem))
    simp [image_eq_zero_of_notMem_tsupport hx']
  have hrhs : (∫ x in U, jac f x i j * ψ x) =
      ∫ x, fderiv ℝ (fun y => f y i) x (basisVec j) * ψ x := by
    have h1 : (∫ x in U, jac f x i j * ψ x) = ∫ x, jac f x i j * ψ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hx' : x ∉ tsupport ψ := fun hmem => hx (hψ_sub hmem)
      simp [image_eq_zero_of_notMem_tsupport hx']
    rw [h1]
    congr 1 with x
    rw [jac_apply (hf_diff x) i j]
  dsimp only [smoothField]
  rw [hlhs, hrhs]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfi'_cont.mul hψ1.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
    ((hfi.continuous.mul hψ'_cont).integrable_of_hasCompactSupport hψ'_supp.mul_left)
    ((hfi.continuous.mul hψ1.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left)
    (fun x _ => hfi_diff x)
    (fun x _ => hψ_d x)

/-- The open square `(-1, 1)^2` is contained in the closed Euclidean ball of radius `2`. -/
private lemma square_subset_closedBall : square ⊆ closedBall (0 : Space 2) 2 := by
  intro x hx
  rw [EuclideanSpace.closedBall_zero_eq 2 (by norm_num), mem_ofPred_eq, Fin.sum_univ_two]
  rcases hx with ⟨hx0, hx1⟩
  have h0 : x 0 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x 0)]
  have h1 : x 1 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x 1)]
  linarith

/-- Every continuous function on `ℝ^2` belongs to `L^1` on the bounded square `(-1, 1)^2`. -/
private lemma continuous_memLp_square {E : Type*} [NormedAddCommGroup E] {g : Space 2 → E}
    (hg : Continuous g) : MemLp g (.ofReal 1) (volume.restrict square) := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  exact (hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 2)).mono_set
    square_subset_closedBall

/-- Every `C^1` map on `ℝ^2` defines a `W^{1,1}` field on the square `(-1,1)^2`. -/
private lemma sobolev_smoothField_square {f : Space 2 → Space 2} (hf : ContDiff ℝ 1 f) :
    sobolev square 1 (smoothField f) :=
  ⟨continuous_memLp_square hf.continuous,
   continuous_memLp_square (continuous_jac hf),
   weakGradient_smoothField square hf⟩

private lemma memLp_linear {n : ℕ} {U : Set (Space n)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : Space n → E}
    (hf : MemLp f (.ofReal 1) (volume.restrict U)) (hg : MemLp g (.ofReal 1) (volume.restrict U))
    (τ : ℝ) : MemLp (fun x => f x + τ • g x) (.ofReal 1) (volume.restrict U) :=
  hf.add (hg.const_smul τ)

/-- `W^{1,1}` fields on `U` are closed under linear combinations `y + τ z`. -/
private lemma sobolev_add_smul {n : ℕ} {U : Set (Space n)} {y z : Field n}
    (hy : sobolev U 1 y) (hz : sobolev U 1 z) (τ : ℝ) :
    sobolev U 1 ⟨fun x => y.val x + τ • z.val x, fun x => y.grad x + τ • z.grad x⟩ := by
  rcases hy with ⟨hy_val, hy_grad, hy_weak⟩
  rcases hz with ⟨hz_val, hz_grad, hz_weak⟩
  refine ⟨memLp_linear hy_val hz_val τ, memLp_linear hy_grad hz_grad τ, ?_⟩
  intro ψ hψ i j
  rcases hψ with ⟨hψ_diff, hψ_supp, hψ_sub⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ_diff.of_le (by simp)
  have hψ_top : MemLp ψ ∞ (volume.restrict U) :=
    hψ1.continuous.memLp_top_of_hasCompactSupport hψ_supp (volume.restrict U)
  have hψ'_cont : Continuous (fun x => fderiv ℝ ψ x (basisVec j)) :=
    (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ'_top : MemLp (fun x => fderiv ℝ ψ x (basisVec j)) ∞ (volume.restrict U) :=
    hψ'_cont.memLp_top_of_hasCompactSupport
      (hψ_supp.fderiv_apply ℝ (basisVec j)) (volume.restrict U)
  have hy_vi : Integrable (fun x => y.val x i) (volume.restrict U) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hy_val))
  have hz_vi : Integrable (fun x => z.val x i) (volume.restrict U) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hz_val))
  have hy_gij : Integrable (fun x => y.grad x i j) (volume.restrict U) :=
    (entryCLM i j).integrable_comp
      (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hy_grad))
  have hz_gij : Integrable (fun x => z.grad x i j) (volume.restrict U) :=
    (entryCLM i j).integrable_comp
      (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hz_grad))
  have hy_lhs : Integrable (fun x => y.val x i * fderiv ℝ ψ x (basisVec j)) (volume.restrict U) :=
    hy_vi.mul_of_top_left hψ'_top
  have hz_lhs : Integrable (fun x => z.val x i * fderiv ℝ ψ x (basisVec j)) (volume.restrict U) :=
    hz_vi.mul_of_top_left hψ'_top
  have hy_rhs : Integrable (fun x => y.grad x i j * ψ x) (volume.restrict U) :=
    hy_gij.mul_of_top_left hψ_top
  have hz_rhs : Integrable (fun x => z.grad x i j * ψ x) (volume.restrict U) :=
    hz_gij.mul_of_top_left hψ_top
  have hlhs_eq : (fun x => (y.val x + τ • z.val x) i * fderiv ℝ ψ x (basisVec j)) =
      (fun x => y.val x i * fderiv ℝ ψ x (basisVec j) +
        τ * (z.val x i * fderiv ℝ ψ x (basisVec j))) := by
    ext x
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hrhs_eq : (fun x => (y.grad x + τ • z.grad x) i j * ψ x) =
      (fun x => y.grad x i j * ψ x + τ * (z.grad x i j * ψ x)) := by
    ext x
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change (∫ x in U, (y.val x + τ • z.val x) i * fderiv ℝ ψ x (basisVec j)) =
    -(∫ x in U, (y.grad x + τ • z.grad x) i j * ψ x)
  rw [hlhs_eq, hrhs_eq,
    integral_add hy_lhs (hz_lhs.const_mul τ),
    integral_const_mul,
    integral_add hy_rhs (hz_rhs.const_mul τ),
    integral_const_mul,
    hy_weak ψ ⟨hψ_diff, hψ_supp, hψ_sub⟩ i j,
    hz_weak ψ ⟨hψ_diff, hψ_supp, hψ_sub⟩ i j]
  ring

/-- The polynomial boundary datum `(x_1, x_1^2 x_2)` is continuously differentiable on `ℝ^2`. -/
private lemma contDiff_datum : ContDiff ℝ 1 datum := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simpa [datum] using (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · simpa [datum] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Pointwise Jacobian matrix of the planar polynomial datum `(x_1, x_1^2 x_2)`. -/
theorem datum_jac (x : Space 2) : jac datum x = !![1, 0; 2*x 0*x 1, x 0 ^ 2] := by
  have hd : DifferentiableAt ℝ datum x := (contDiff_datum.differentiable one_ne_zero) x
  let p0 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : Space 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : Space 2 => datum y 0) p0 x := by
    simpa [datum, p0] using p0.hasFDerivAt (x := x)
  have h1_eq : (fun y : Space 2 => datum y 1) = fun y : Space 2 => (y 0 * y 0) * y 1 := by
    ext y
    simp [datum, sq]
  have h1 : HasFDerivAt (fun y : Space 2 => datum y 1)
      ((x 0 * x 0) • p1 + x 1 • (x 0 • p0 + x 0 • p0)) x := by
    rw [h1_eq]
    exact ((p0.hasFDerivAt (x := x)).mul (p0.hasFDerivAt (x := x))).mul (p1.hasFDerivAt (x := x))
  ext i j
  rw [jac_apply hd i j]
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · erw [h0.fderiv]
    fin_cases j <;> simp [p0, basisVec]
  · erw [h1.fderiv]
    change x 0 * x 0 * p1 (basisVec j) +
      x 1 * (x 0 * p0 (basisVec j) + x 0 * p0 (basisVec j)) = _
    fin_cases j <;> simp [p0, p1, basisVec] <;> ring

/-- The polynomial datum `(x_1, x_1^2 x_2)` belongs to `W^{1,1}` on the square `(-1,1)^2` with its
classical Jacobian as weak gradient. -/
theorem datum_sobolev : sobolev square 1 ⟨datum, fun x => !![1, 0; 2*x 0*x 1, x 0 ^ 2]⟩ := by
  have h := sobolev_smoothField_square contDiff_datum
  rwa [smoothField, funext datum_jac] at h

/-- Perturbing a `W^{1,1}` field on the square `(-1,1)^2` by a compactly supported smooth test map
preserves `W^{1,1}` membership. -/
theorem variation_sobolev {y : Field 2} (hy : sobolev square 1 y)
    {φ : Space 2 → Space 2} (hφ : test square φ) (τ : ℝ) :
    sobolev square 1 (variation y τ φ) :=
  sobolev_add_smul hy (sobolev_smoothField_square (hφ.1.of_le (by simp))) τ

end Elastic
