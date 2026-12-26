-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.SectorBounds

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### Matrix estimates in the Frobenius norm -/

/-- The sum of the three singular terms of the energy density. -/
def singularDensity (p s : ℝ) (A : Mat 3) : ℝ :=
  ‖A‖ ^ p + ‖cof A‖ ^ p + |A.det| ^ (-s)

theorem singularDensity_nonneg (p s : ℝ) (A : Mat 3) : 0 ≤ singularDensity p s A := by
  unfold singularDensity
  positivity

/-- For an orientation-preserving derivative the last term is `(det A)^(-s)`. -/
theorem singularDensity_of_det_pos (p s : ℝ) {A : Mat 3} (hA : 0 < A.det) :
    singularDensity p s A = ‖A‖ ^ p + ‖cof A‖ ^ p + A.det ^ (-s) := by
  rw [singularDensity, abs_of_pos hA]

/-- The cofactor matrix is multiplicative. -/
theorem chart_cof_mul (A B : Mat 3) : cof (A * B) = cof A * cof B := by
  simp only [cof, Matrix.adjugate_mul_distrib, Matrix.transpose_mul]

/-- By the identity of Lagrange, `|cof A|² = ∑_{i<j} (|aᵢ|²|aⱼ|² - (aᵢ·aⱼ)²) ≤ |A|⁴`
for the rows `aᵢ` of `A`. -/
theorem norm_cof_le_sq (A : Mat 3) : ‖cof A‖ ≤ ‖A‖ ^ 2 := by
  rw [frobenius_norm_eq_sqrt, frobenius_norm_eq_sqrt, Real.sq_sqrt (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have lagrange : (∑ i, ∑ j, A i j ^ 2) ^ 2 - ∑ i, ∑ j, cof A i j ^ 2 =
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) ^ 2 +
      (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) ^ 2 +
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) +
      (A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) * (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) +
      (A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2) * (A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2) +
      (A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2) ^ 2 +
      (A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2) ^ 2 +
      (A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2) ^ 2 := by
    simp only [cof, Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.transpose_apply]
    simp
    ring
  have remainder : 0 ≤ (∑ i, ∑ j, A i j ^ 2) ^ 2 - ∑ i, ∑ j, cof A i j ^ 2 := by
    rw [lagrange]
    positivity
  linarith

theorem norm_one_mat : ‖(1 : Mat 3)‖ = Real.sqrt 3 := by
  rw [frobenius_norm_eq_sqrt]
  congr 1
  simp [Matrix.one_apply]

/-- `A (cof A)ᵀ = (det A) 1` gives `√3 |det A| ≤ |A|³`. -/
theorem abs_det_le_cube (A : Mat 3) : |A.det| ≤ ‖A‖ ^ 3 := by
  have product : ‖A * A.adjugate‖ = |A.det| * Real.sqrt 3 := by
    rw [Matrix.mul_adjugate, norm_smul, Real.norm_eq_abs, norm_one_mat]
  have cofactor : ‖A.adjugate‖ ≤ ‖A‖ ^ 2 := by
    rw [← Matrix.frobenius_norm_transpose]
    exact norm_cof_le_sq A
  have root : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.2 (by norm_num)
  calc
    |A.det| ≤ |A.det| * Real.sqrt 3 := le_mul_of_one_le_right (abs_nonneg _) root
    _ = ‖A * A.adjugate‖ := product.symm
    _ ≤ ‖A‖ * ‖A.adjugate‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖A‖ * ‖A‖ ^ 2 := by gcongr
    _ = ‖A‖ ^ 3 := by ring

theorem norm_chart_product_le {A J B : Mat 3} {M₁ M₂ : ℝ} (hA : ‖A‖ ≤ M₁) (hB : ‖B‖ ≤ M₂) :
    ‖A * J * B‖ ≤ M₁ * M₂ * ‖J‖ := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg A).trans hA
  calc
    ‖A * J * B‖ ≤ ‖A * J‖ * ‖B‖ := Matrix.frobenius_norm_mul _ _
    _ ≤ ‖A‖ * ‖J‖ * ‖B‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ ≤ M₁ * ‖J‖ * M₂ := by gcongr
    _ = M₁ * M₂ * ‖J‖ := by ring

theorem norm_cof_chart_product_le {A J B : Mat 3} {M₁ M₂ : ℝ} (hA : ‖A‖ ≤ M₁)
    (hB : ‖B‖ ≤ M₂) : ‖cof (A * J * B)‖ ≤ M₁ ^ 2 * M₂ ^ 2 * ‖cof J‖ := by
  rw [chart_cof_mul, chart_cof_mul]
  exact norm_chart_product_le
    ((norm_cof_le_sq A).trans (pow_le_pow_left₀ (norm_nonneg A) hA 2))
    ((norm_cof_le_sq B).trans (pow_le_pow_left₀ (norm_nonneg B) hB 2))

theorem abs_det_chart_product_rpow_le {A J B : Mat 3} {m₁ m₂ s : ℝ} (hs : 0 ≤ s)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hA : m₁ ≤ |A.det|) (hB : m₂ ≤ |B.det|) :
    |(A * J * B).det| ^ (-s) ≤ (m₁ * m₂) ^ (-s) * |J.det| ^ (-s) := by
  have factor : |(A * J * B).det| = |A.det| * |B.det| * |J.det| := by
    rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul]
    ring
  rw [factor, Real.mul_rpow (by positivity) (abs_nonneg _)]
  gcongr ?_ * _
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul hA hB hm₂.le (abs_nonneg _)) (by linarith)

/-- The factor by which chart derivatives with `|A| ≤ M₁`, `|B| ≤ M₂`,
`|det A| ≥ m₁`, `|det B| ≥ m₂` can increase the singular density. -/
def chartConstant (p s M₁ M₂ m₁ m₂ : ℝ) : ℝ :=
  (M₁ * M₂) ^ p + (M₁ ^ 2 * M₂ ^ 2) ^ p + (m₁ * m₂) ^ (-s)

theorem singularDensity_chart_product_le {p s M₁ M₂ m₁ m₂ : ℝ} {A J B : Mat 3} (hp : 0 ≤ p)
    (hs : 0 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hA : ‖A‖ ≤ M₁) (hB : ‖B‖ ≤ M₂)
    (hdA : m₁ ≤ |A.det|) (hdB : m₂ ≤ |B.det|) :
    singularDensity p s (A * J * B) ≤ chartConstant p s M₁ M₂ m₁ m₂ * singularDensity p s J := by
  have hM₁ : 0 ≤ M₁ := (norm_nonneg A).trans hA
  have hM₂ : 0 ≤ M₂ := (norm_nonneg B).trans hB
  have h1 : ‖A * J * B‖ ^ p ≤ (M₁ * M₂) ^ p * ‖J‖ ^ p := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_chart_product_le hA hB) hp
  have h2 : ‖cof (A * J * B)‖ ^ p ≤ (M₁ ^ 2 * M₂ ^ 2) ^ p * ‖cof J‖ ^ p := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_cof_chart_product_le hA hB) hp
  have h3 := abs_det_chart_product_rpow_le (J := J) hs hm₁ hm₂ hdA hdB
  have c1 : 0 ≤ (M₁ * M₂) ^ p := by positivity
  have c2 : 0 ≤ (M₁ ^ 2 * M₂ ^ 2) ^ p := by positivity
  have c3 : 0 ≤ (m₁ * m₂) ^ (-s) := by positivity
  have x1 : 0 ≤ ‖J‖ ^ p := by positivity
  have x2 : 0 ≤ ‖cof J‖ ^ p := by positivity
  have x3 : 0 ≤ |J.det| ^ (-s) := by positivity
  unfold singularDensity chartConstant
  nlinarith [mul_nonneg c1 x2, mul_nonneg c1 x3, mul_nonneg c2 x1, mul_nonneg c2 x3,
    mul_nonneg c3 x1, mul_nonneg c3 x2]

/-! ### The matrix of the derivative -/

/-- `jac f x` is the standard-basis matrix of `fderiv ℝ f x`. -/
theorem chart_jac_eq_toMatrix (f : Space 3 → Space 3) (x : Space 3) :
    jac f x = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fderiv ℝ f x).toLinearMap := by
  ext i j
  simp [jac, LinearMap.toMatrix_apply, basisVec]

theorem chart_det_jac (f : Space 3 → Space 3) (x : Space 3) :
    (jac f x).det = (fderiv ℝ f x).det := by
  rw [chart_jac_eq_toMatrix, LinearMap.det_toMatrix]

/-- The chain rule for the matrices of partial derivatives. -/
theorem chart_jac_comp {f g : Space 3 → Space 3} {x : Space 3}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    jac (f ∘ g) x = jac f (g x) * jac g x := by
  rw [chart_jac_eq_toMatrix, chart_jac_eq_toMatrix, chart_jac_eq_toMatrix, fderiv_comp x hf hg,
    ← LinearMap.toMatrix_comp]
  rfl

/-- The field `jac f`, zero at points of nondifferentiability, is measurable. -/
theorem aestronglyMeasurable_jac (f : Space 3 → Space 3) (μ : Measure (Space 3)) :
    AEStronglyMeasurable (jac f) μ := by
  have entry (i j : Fin 3) : Measurable fun x => jac f x i j :=
    (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).measurable.comp
      (measurable_fderiv_apply_const ℝ f (basisVec j))
  have field : Measurable fun x => (fun i j => jac f x i j : Fin 3 → Fin 3 → ℝ) :=
    measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => entry i j
  exact field.aestronglyMeasurable

/-! ### Integrated estimates -/

/-- The quantitative estimate for an arbitrary matrix field `G`. The weight `w` stands for
the volume factor of the source chart. No measurability of the fields is needed. -/
theorem lintegral_chart_product_le {p s M₁ M₂ m₁ m₂ K : ℝ} {D : Set (Space 3)}
    (hD : MeasurableSet D) (hp : 0 ≤ p) (hs : 0 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {A G B : Space 3 → Mat 3} {w : Space 3 → ℝ} (hA : ∀ x ∈ D, ‖A x‖ ≤ M₁)
    (hB : ∀ x ∈ D, ‖B x‖ ≤ M₂) (hdA : ∀ x ∈ D, m₁ ≤ |(A x).det|)
    (hdB : ∀ x ∈ D, m₂ ≤ |(B x).det|) (hw : ∀ x ∈ D, |w x| ≤ K) :
    ∫⁻ x in D, ENNReal.ofReal (|w x| * singularDensity p s (A x * G x * B x)) ≤
      ENNReal.ofReal (K * chartConstant p s M₁ M₂ m₁ m₂) *
        ∫⁻ x in D, ENNReal.ofReal (singularDensity p s (G x)) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hD fun x hx => ?_
  rw [← ENNReal.ofReal_mul' (singularDensity_nonneg _ _ _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have pointwise := singularDensity_chart_product_le (J := G x) hp hs hm₁ hm₂
    (hA x hx) (hB x hx) (hdA x hx) (hdB x hx)
  calc
    |w x| * singularDensity p s (A x * G x * B x)
        ≤ K * (chartConstant p s M₁ M₂ m₁ m₂ * singularDensity p s (G x)) :=
      mul_le_mul (hw x hx) pointwise (singularDensity_nonneg _ _ _)
        ((abs_nonneg _).trans (hw x hx))
    _ = _ := by ring

theorem aestronglyMeasurable_singularDensity {p s : ℝ} {μ : Measure (Space 3)}
    {G : Space 3 → Mat 3} (hG : AEStronglyMeasurable G μ) :
    AEStronglyMeasurable (fun x => singularDensity p s (G x)) μ := by
  have hcof : AEStronglyMeasurable (fun x => cof (G x)) μ :=
    continuous_cof.comp_aestronglyMeasurable hG
  have hdet : AEStronglyMeasurable (fun x => (G x).det) μ :=
    (Continuous.matrix_det continuous_id).comp_aestronglyMeasurable hG
  exact (((hG.norm.aemeasurable.pow_const p).add (hcof.norm.aemeasurable.pow_const p)).add
    (hdet.norm.aemeasurable.pow_const (-s))).aestronglyMeasurable

theorem aestronglyMeasurable_chart_product {μ : Measure (Space 3)} {A G B : Space 3 → Mat 3}
    (hA : AEStronglyMeasurable A μ) (hG : AEStronglyMeasurable G μ)
    (hB : AEStronglyMeasurable B μ) : AEStronglyMeasurable (fun x => A x * G x * B x) μ :=
  (hA.mul hG).mul hB

theorem integrableOn_chart_product {p s M₁ M₂ m₁ m₂ K : ℝ} {D : Set (Space 3)}
    (hD : MeasurableSet D) (hp : 0 ≤ p) (hs : 0 ≤ s) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {A G B : Space 3 → Mat 3} {w : Space 3 → ℝ} (hA : ∀ x ∈ D, ‖A x‖ ≤ M₁)
    (hB : ∀ x ∈ D, ‖B x‖ ≤ M₂) (hdA : ∀ x ∈ D, m₁ ≤ |(A x).det|)
    (hdB : ∀ x ∈ D, m₂ ≤ |(B x).det|) (hw : ∀ x ∈ D, |w x| ≤ K)
    (mA : AEStronglyMeasurable A (volume.restrict D))
    (mG : AEStronglyMeasurable G (volume.restrict D))
    (mB : AEStronglyMeasurable B (volume.restrict D))
    (mw : AEStronglyMeasurable w (volume.restrict D))
    (hG : ∫⁻ x in D, ENNReal.ofReal (singularDensity p s (G x)) < ⊤) :
    IntegrableOn (fun x => |w x| * singularDensity p s (A x * G x * B x)) D := by
  refine (lintegral_ofReal_ne_top_iff_integrable
    (mw.norm.mul (aestronglyMeasurable_singularDensity
      (aestronglyMeasurable_chart_product mA mG mB)))
    (Eventually.of_forall fun x =>
      mul_nonneg (abs_nonneg _) (singularDensity_nonneg _ _ _))).1 (ne_of_lt ?_)
  exact (lintegral_chart_product_le hD hp hs hm₁ hm₂ hA hB hdA hdB hw).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG)

/-- Proposition 4.1, Step 4, under chart derivatives. One exponent `b`, which depends only on
`p` and `s`, serves all boxes and all bounded chart derivatives `A`, `B` with determinants
bounded away from zero, and all bounded weights `w`. -/
theorem sector_chart_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s) (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ p * (1 - b) < 1 ∧ s * (2 * b - 1) < 1 ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ θ₀ θ₁ τ₀ τ₁ M m K : ℝ, 0 < m →
      ∀ (A B : Space 3 → Mat 3) (w : Space 3 → ℝ),
        (∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, ‖A x‖ ≤ M ∧ ‖B x‖ ≤ M ∧
          m ≤ |(A x).det| ∧ m ≤ |(B x).det| ∧ |w x| ≤ K) →
        AEStronglyMeasurable A (volume.restrict (sectorBox R θ₀ θ₁ τ₀ τ₁)) →
        AEStronglyMeasurable B (volume.restrict (sectorBox R θ₀ θ₁ τ₀ τ₁)) →
        AEStronglyMeasurable w (volume.restrict (sectorBox R θ₀ θ₁ τ₀ τ₁)) →
        IntegrableOn (fun x => |w x| * (‖A x * jac (sectorMap b) x * B x‖ ^ p +
          ‖cof (A x * jac (sectorMap b) x * B x)‖ ^ p +
          |(A x * jac (sectorMap b) x * B x).det| ^ (-s))) (sectorBox R θ₀ θ₁ τ₀ τ₁) ∧
        ∫⁻ x in sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal
          (|w x| * (‖A x * jac (sectorMap b) x * B x‖ ^ p +
          ‖cof (A x * jac (sectorMap b) x * B x)‖ ^ p +
          |(A x * jac (sectorMap b) x * B x).det| ^ (-s))) ≤
          ENNReal.ofReal (K * ((M * M) ^ p + (M ^ 2 * M ^ 2) ^ p + (m * m) ^ (-s))) *
            ∫⁻ x in sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal (‖jac (sectorMap b) x‖ ^ p +
              ‖cof (jac (sectorMap b) x)‖ ^ p + |(jac (sectorMap b) x).det| ^ (-s)) ∧
        ∫⁻ x in sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal
          (|w x| * (‖A x * jac (sectorMap b) x * B x‖ ^ p +
          ‖cof (A x * jac (sectorMap b) x * B x)‖ ^ p +
          |(A x * jac (sectorMap b) x * B x).det| ^ (-s))) < ⊤ := by
  obtain ⟨b, hhalf, hb1, hpb, hsb, hbox⟩ := sector_box_energy hp hs hr
  have hp0 : 0 ≤ p := by linarith
  refine ⟨b, hhalf, hb1, hpb, hsb, ?_⟩
  intro R hR hR1 θ₀ θ₁ τ₀ τ₁ M m K hm A B w bounds mA mB mw
  have hD := (isOpen_sectorBox R θ₀ θ₁ τ₀ τ₁).measurableSet
  have finite := (hbox R hR hR1 θ₀ θ₁ τ₀ τ₁).2
  have mG : AEStronglyMeasurable (jac (sectorMap b))
      (volume.restrict (sectorBox R θ₀ θ₁ τ₀ τ₁)) :=
    aestronglyMeasurable_jac _ _
  have estimate := lintegral_chart_product_le (G := jac (sectorMap b)) hD hp0 hs.le hm hm
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.1)
    (fun x hx => (bounds x hx).2.2.1) (fun x hx => (bounds x hx).2.2.2.1)
    (fun x hx => (bounds x hx).2.2.2.2)
  exact ⟨integrableOn_chart_product hD hp0 hs.le hm hm
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.1)
    (fun x hx => (bounds x hx).2.2.1) (fun x hx => (bounds x hx).2.2.2.1)
    (fun x hx => (bounds x hx).2.2.2.2) mA mG mB mw finite, estimate,
    estimate.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top finite)⟩

/-! ### The derivative of the map between the charts -/

/-- If `Y ∘ Φ = T` near `x` and `Φ` is continuously differentiable with an invertible
derivative at `x`, and `T` is differentiable there, then `Y` is differentiable at `Φ x`
with derivative `DT(x) DΦ(x)⁻¹`. -/
theorem jac_of_chart {Φ Y T : Space 3 → Space 3} {D : Set (Space 3)} (hD : IsOpen D)
    {x : Space 3} (hx : x ∈ D) (hΦ : ContDiffOn ℝ 1 Φ D) (hdet : (jac Φ x).det ≠ 0)
    (hT : DifferentiableAt ℝ T x) (hY : ∀ y ∈ D, Y (Φ y) = T y) :
    DifferentiableAt ℝ Y (Φ x) ∧ jac Y (Φ x) = jac T x * (jac Φ x)⁻¹ := by
  have smooth : ContDiffAt ℝ 1 Φ x := hΦ.contDiffAt (hD.mem_nhds hx)
  have hdet' : (fderiv ℝ Φ x).det ≠ 0 := by rwa [← chart_det_jac]
  let e := (fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero hdet'
  have strict : HasStrictFDerivAt Φ (e : Space 3 →L[ℝ] Space 3) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact smooth.hasStrictFDerivAt_fderiv one_ne_zero
  have hTg : DifferentiableAt ℝ T (strict.localInverse Φ e x (Φ x)) := by
    rwa [strict.localInverse_apply_image]
  have local_eq : Y =ᶠ[𝓝 (Φ x)] T ∘ strict.localInverse Φ e x := by
    filter_upwards [strict.eventually_right_inverse,
      strict.localInverse_tendsto.eventually (hD.mem_nhds hx)] with z hz hzD
    rw [Function.comp_apply, ← hY _ hzD, hz]
  have hYdiff : DifferentiableAt ℝ Y (Φ x) :=
    (hTg.comp (Φ x) strict.to_localInverse.hasFDerivAt.differentiableAt).congr_of_eventuallyEq
      local_eq
  refine ⟨hYdiff, ?_⟩
  have hYΦ : Y ∘ Φ =ᶠ[𝓝 x] T := by
    filter_upwards [hD.mem_nhds hx] with y hy using hY y hy
  have product : jac Y (Φ x) * jac Φ x = jac T x := by
    rw [← chart_jac_comp hYdiff (smooth.differentiableAt one_ne_zero)]
    unfold jac
    rw [hYΦ.fderiv_eq]
  rw [← product, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hdet)]

/-- In the charts the derivative of `Y = Ψ ∘ sectorMap b ∘ Φ⁻¹` is the product of the
target chart derivative, the model derivative and the inverse source chart derivative. -/
theorem jac_sector_chart {b : ℝ} {Φ Ψ Y : Space 3 → Space 3} {D : Set (Space 3)}
    (hD : IsOpen D) (hpos : D ⊆ {x | 0 < x 0}) {x : Space 3} (hx : x ∈ D)
    (hΦ : ContDiffOn ℝ 1 Φ D) (hdet : (jac Φ x).det ≠ 0)
    (hΨ : ∀ y ∈ D, DifferentiableAt ℝ Ψ (sectorMap b y))
    (hY : ∀ y ∈ D, Y (Φ y) = Ψ (sectorMap b y)) :
    DifferentiableAt ℝ Y (Φ x) ∧
      jac Y (Φ x) = jac Ψ (sectorMap b x) * jac (sectorMap b) x * (jac Φ x)⁻¹ := by
  have model : DifferentiableAt ℝ (sectorMap b) x :=
    (hasFDerivAt_sectorMap b (hpos hx)).differentiableAt
  rw [← chart_jac_comp (hΨ x hx) model]
  exact jac_of_chart hD hx hΦ hdet ((hΨ x hx).comp x model) hY

/-- Bounds for the inverse of a matrix with `|P| ≤ M` and `|det P| ≥ m`. -/
theorem inverse_chart_bounds {P : Mat 3} {M m : ℝ} (hm : 0 < m) (hP : ‖P‖ ≤ M)
    (hdet : m ≤ |P.det|) :
    ‖P⁻¹‖ ≤ M ^ 2 / m ∧ (M ^ 3)⁻¹ ≤ |(P⁻¹).det| ∧ |P.det| ≤ M ^ 3 := by
  have cube : |P.det| ≤ M ^ 3 :=
    (abs_det_le_cube P).trans (pow_le_pow_left₀ (norm_nonneg P) hP 3)
  have positive : 0 < |P.det| := hm.trans_le hdet
  refine ⟨?_, ?_, cube⟩
  · have cofactor : ‖P.adjugate‖ ≤ M ^ 2 := by
      rw [← Matrix.frobenius_norm_transpose]
      exact (norm_cof_le_sq P).trans (pow_le_pow_left₀ (norm_nonneg P) hP 2)
    rw [Matrix.inv_def, Ring.inverse_eq_inv', norm_smul, norm_inv, Real.norm_eq_abs,
      inv_mul_eq_div]
    exact div_le_div₀ (by positivity) cofactor hm hdet
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv]
    exact inv_anti₀ positive cube

/-! ### The energy on the image of a source chart -/

/-- Change of variables turns the energy on the image of a chart into an integral on the
coordinate domain with the volume factor `|det DΦ|`. -/
theorem lintegral_chart_image {Φ : Space 3 → Space 3} {D : Set (Space 3)} (hD : IsOpen D)
    (hΦ : ContDiffOn ℝ 1 Φ D) (hinj : InjOn Φ D) {F : Space 3 → ℝ} :
    ∫⁻ z in Φ '' D, ENNReal.ofReal (F z) =
      ∫⁻ x in D, ENNReal.ofReal (|(jac Φ x).det| * F (Φ x)) := by
  have derivative : ∀ x ∈ D, HasFDerivWithinAt Φ (fderiv ℝ Φ x) D x := fun x hx =>
    ((hΦ.contDiffAt (hD.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD.measurableSet derivative hinj]
  refine setLIntegral_congr_fun hD.measurableSet fun x _ => ?_
  rw [chart_det_jac, ENNReal.ofReal_mul (abs_nonneg _)]

/-- The explicit bound for the energy of `Y = Ψ ∘ sectorMap b ∘ Φ⁻¹` on the image `Φ(D)`. -/
theorem lintegral_sector_chart_image_le {p s b M₁ M₂ m₁ m₂ : ℝ} {D : Set (Space 3)}
    (hD : IsOpen D) (hpos : D ⊆ {x | 0 < x 0}) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hM₂ : 0 < M₂) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) {Φ Ψ Y : Space 3 → Space 3}
    (hΦ : ContDiffOn ℝ 1 Φ D) (hinj : InjOn Φ D)
    (hΦM : ∀ x ∈ D, ‖jac Φ x‖ ≤ M₂) (hΦm : ∀ x ∈ D, m₂ ≤ |(jac Φ x).det|)
    (hΨ : ∀ x ∈ D, DifferentiableAt ℝ Ψ (sectorMap b x))
    (hΨM : ∀ x ∈ D, ‖jac Ψ (sectorMap b x)‖ ≤ M₁)
    (hΨm : ∀ x ∈ D, m₁ ≤ |(jac Ψ (sectorMap b x)).det|)
    (hY : ∀ x ∈ D, Y (Φ x) = Ψ (sectorMap b x)) :
    ∫⁻ z in Φ '' D, ENNReal.ofReal (singularDensity p s (jac Y z)) ≤
      ENNReal.ofReal (M₂ ^ 3 * chartConstant p s M₁ (M₂ ^ 2 / m₂) m₁ (M₂ ^ 3)⁻¹) *
        ∫⁻ x in D, ENNReal.ofReal (singularDensity p s (jac (sectorMap b) x)) := by
  have inverse (x : Space 3) (hx : x ∈ D) :=
    inverse_chart_bounds hm₂ (hΦM x hx) (hΦm x hx)
  rw [lintegral_chart_image hD hΦ hinj]
  have transfer : ∫⁻ x in D, ENNReal.ofReal
      (|(jac Φ x).det| * singularDensity p s (jac Y (Φ x))) =
      ∫⁻ x in D, ENNReal.ofReal (|(jac Φ x).det| * singularDensity p s
        (jac Ψ (sectorMap b x) * jac (sectorMap b) x * (jac Φ x)⁻¹)) := by
    refine setLIntegral_congr_fun hD.measurableSet fun x hx => ?_
    have invertible : (jac Φ x).det ≠ 0 := abs_pos.1 (hm₂.trans_le (hΦm x hx))
    simp only [(jac_sector_chart hD hpos hx hΦ invertible hΨ hY).2]
  rw [transfer]
  exact lintegral_chart_product_le hD.measurableSet hp hs hm₁ (by positivity) hΨM
    (fun x hx => (inverse x hx).1) hΨm (fun x hx => (inverse x hx).2.1)
    (fun x hx => (inverse x hx).2.2)

/-- Proposition 4.1, Step 4, in the charts. The map `Y` is `Ψ ∘ sectorMap b ∘ Φ⁻¹` on the
image of the box, `Φ` is a continuously differentiable injective source chart, and the
derivatives of `Φ` and `Ψ` are bounded with determinants bounded away from zero. -/
theorem sector_chart_image_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s) (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ p * (1 - b) < 1 ∧ s * (2 * b - 1) < 1 ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ θ₀ θ₁ τ₀ τ₁ M m : ℝ, 0 < M → 0 < m →
      ∀ Φ Ψ Y : Space 3 → Space 3,
        ContDiffOn ℝ 1 Φ (sectorBox R θ₀ θ₁ τ₀ τ₁) → InjOn Φ (sectorBox R θ₀ θ₁ τ₀ τ₁) →
        (∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, ‖jac Φ x‖ ≤ M ∧ m ≤ |(jac Φ x).det|) →
        (∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, DifferentiableAt ℝ Ψ (sectorMap b x) ∧
          ‖jac Ψ (sectorMap b x)‖ ≤ M ∧ m ≤ |(jac Ψ (sectorMap b x)).det|) →
        (∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, Y (Φ x) = Ψ (sectorMap b x)) →
        IntegrableOn (fun z => ‖jac Y z‖ ^ p + ‖cof (jac Y z)‖ ^ p + |(jac Y z).det| ^ (-s))
          (Φ '' sectorBox R θ₀ θ₁ τ₀ τ₁) ∧
        ∫⁻ z in Φ '' sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal
          (‖jac Y z‖ ^ p + ‖cof (jac Y z)‖ ^ p + |(jac Y z).det| ^ (-s)) < ⊤ := by
  obtain ⟨b, hhalf, hb1, hpb, hsb, hbox⟩ := sector_box_energy hp hs hr
  refine ⟨b, hhalf, hb1, hpb, hsb, ?_⟩
  intro R hR hR1 θ₀ θ₁ τ₀ τ₁ M m hM hm Φ Ψ Y hΦ hinj hΦb hΨb hY
  have finite : ∫⁻ z in Φ '' sectorBox R θ₀ θ₁ τ₀ τ₁,
      ENNReal.ofReal (singularDensity p s (jac Y z)) < ⊤ :=
    (lintegral_sector_chart_image_le (isOpen_sectorBox R θ₀ θ₁ τ₀ τ₁)
      (sectorBox_subset_pos R θ₀ θ₁ τ₀ τ₁) (by linarith) hs.le hM hm hm hΦ hinj
      (fun x hx => (hΦb x hx).1) (fun x hx => (hΦb x hx).2) (fun x hx => (hΨb x hx).1)
      (fun x hx => (hΨb x hx).2.1) (fun x hx => (hΨb x hx).2.2) hY).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hbox R hR hR1 θ₀ θ₁ τ₀ τ₁).2)
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable
    (aestronglyMeasurable_singularDensity (aestronglyMeasurable_jac Y _))
    (Eventually.of_forall fun z => singularDensity_nonneg p s (jac Y z))).1 finite.ne, finite⟩

/-! ### Bounds for the chart derivatives

The source charts of Step 4 are bi-Lipschitz on the boxes. The target chart is a
diffeomorphism of a neighbourhood of a compact set. Both give the bounds used above. -/

theorem fderiv_eq_jac_mulVec (f : Space 3 → Space 3) (x v : Space 3) :
    fderiv ℝ f x v = WithLp.toLp 2 (Matrix.mulVec (jac f x) v.ofLp) := by
  have expand : v = ∑ j, v j • basisVec j := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, basisVec]
  ext i
  conv_lhs => rw [expand]
  simp [Matrix.mulVec, dotProduct, jac, Fin.sum_univ_three, mul_comm]

/-- A matrix whose columns have length at most `c` has norm at most `√3 c`. -/
theorem norm_le_of_columns {A : Mat 3} {c : ℝ} (hc : 0 ≤ c)
    (columns : ∀ j, ‖(WithLp.toLp 2 fun i => A i j : Space 3)‖ ≤ c) :
    ‖A‖ ≤ Real.sqrt 3 * c := by
  have square (j : Fin 3) : ∑ i, A i j ^ 2 ≤ c ^ 2 := by
    have bound := pow_le_pow_left₀ (norm_nonneg _) (columns j) 2
    simpa [EuclideanSpace.norm_sq_eq] using bound
  rw [frobenius_norm_eq_sqrt, Finset.sum_comm]
  calc
    Real.sqrt (∑ j, ∑ i, A i j ^ 2) ≤ Real.sqrt (3 * c ^ 2) := by
      apply Real.sqrt_le_sqrt
      calc
        ∑ j, ∑ i, A i j ^ 2 ≤ ∑ _j : Fin 3, c ^ 2 := Finset.sum_le_sum fun j _ => square j
        _ = 3 * c ^ 2 := by simp
    _ = Real.sqrt 3 * c := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc]

/-- A lower Lipschitz bound passes to the derivative. -/
theorem le_norm_fderiv_of_lower_lipschitz {Φ : Space 3 → Space 3} {D : Set (Space 3)}
    (hD : IsOpen D) {x : Space 3} (hx : x ∈ D) (hΦ : DifferentiableAt ℝ Φ x) {L : ℝ}
    (lower : ∀ y ∈ D, ∀ z ∈ D, dist y z ≤ L * dist (Φ y) (Φ z)) (v : Space 3) :
    ‖v‖ ≤ L * ‖fderiv ℝ Φ x v‖ := by
  have slope := ((hΦ.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm).const_mul L
  refine ge_of_tendsto slope ?_
  have line : Tendsto (fun t : ℝ => x + t • v) (𝓝[≠] 0) (𝓝 x) := by
    have continuous_line : Continuous fun t : ℝ => x + t • v := by fun_prop
    have limit := continuous_line.tendsto 0
    simp only [zero_smul, add_zero] at limit
    exact limit.mono_left nhdsWithin_le_nhds
  filter_upwards [line.eventually (hD.mem_nhds hx), self_mem_nhdsWithin] with t ht ht0
  have positive : 0 < |t| := abs_pos.2 ht0
  have bound := lower _ ht x hx
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at bound
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  calc
    ‖v‖ = |t|⁻¹ * (|t| * ‖v‖) := by rw [inv_mul_cancel_left₀ positive.ne']
    _ ≤ |t|⁻¹ * (L * ‖Φ (x + t • v) - Φ x‖) := by gcongr
    _ = L * (|t|⁻¹ * ‖Φ (x + t • v) - Φ x‖) := by ring

/-- The derivative of a bi-Lipschitz chart satisfies `|DΦ| ≤ √3 L` and
`|det DΦ| ≥ (√3 L')⁻³`. -/
theorem chart_bounds_of_bilipschitz {Φ : Space 3 → Space 3} {D : Set (Space 3)}
    (hD : IsOpen D) {x : Space 3} (hx : x ∈ D) (hΦ : DifferentiableAt ℝ Φ x) {L L' : ℝ}
    (hL : 0 ≤ L) (hL' : 0 < L')
    (upper : ∀ y ∈ D, ∀ z ∈ D, dist (Φ y) (Φ z) ≤ L * dist y z)
    (lower : ∀ y ∈ D, ∀ z ∈ D, dist y z ≤ L' * dist (Φ y) (Φ z)) :
    ‖jac Φ x‖ ≤ Real.sqrt 3 * L ∧ ((Real.sqrt 3 * L') ^ 3)⁻¹ ≤ |(jac Φ x).det| := by
  have unit (j : Fin 3) : ‖(basisVec j : Space 3)‖ = 1 := by simp [basisVec]
  have expansion := le_norm_fderiv_of_lower_lipschitz hD hx hΦ lower
  constructor
  · refine norm_le_of_columns hL fun j => ?_
    have operator : ‖fderiv ℝ Φ x‖ ≤ L := by
      refine hΦ.hasFDerivAt.le_of_lip' hL ?_
      filter_upwards [hD.mem_nhds hx] with y hy
      simpa [dist_eq_norm] using upper y hy x hx
    calc
      ‖(WithLp.toLp 2 fun i => jac Φ x i j : Space 3)‖ = ‖fderiv ℝ Φ x (basisVec j)‖ := rfl
      _ ≤ ‖fderiv ℝ Φ x‖ * ‖(basisVec j : Space 3)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ L := by rw [unit, mul_one]; exact operator
  · have hdet : (jac Φ x).det ≠ 0 := by
      intro zero
      obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.2 zero
      have bound := expansion (WithLp.toLp 2 v)
      rw [fderiv_eq_jac_mulVec, hker] at bound
      have small : ‖(WithLp.toLp 2 v : Space 3)‖ ≤ 0 := by simpa using bound
      have vanish : (WithLp.toLp 2 v : Space 3) = 0 := norm_le_zero_iff.1 small
      exact hv (by simpa using vanish)
    have inverse : ‖(jac Φ x)⁻¹‖ ≤ Real.sqrt 3 * L' := by
      refine norm_le_of_columns hL'.le fun j => ?_
      have column : (fun i => (jac Φ x)⁻¹ i j) = Matrix.mulVec (jac Φ x)⁻¹ (Pi.single j 1) := by
        rw [Matrix.mulVec_single_one]
        rfl
      have image : fderiv ℝ Φ x (WithLp.toLp 2 fun i => (jac Φ x)⁻¹ i j) = basisVec j := by
        rw [fderiv_eq_jac_mulVec, column, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
        rfl
      have bound := expansion (WithLp.toLp 2 fun i => (jac Φ x)⁻¹ i j)
      rwa [image, unit, mul_one] at bound
    have cube := (abs_det_le_cube (jac Φ x)⁻¹).trans
      (pow_le_pow_left₀ (norm_nonneg _) inverse 3)
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv] at cube
    exact inv_le_of_inv_le₀ (abs_pos.2 hdet) cube

/-- A continuously differentiable map with invertible derivative on a compact set satisfies
uniform bounds for the derivative and the determinant there. -/
theorem exists_chart_bounds_of_isCompact {Ψ : Space 3 → Space 3} {V K : Set (Space 3)}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hdet : ∀ y ∈ K, (jac Ψ y).det ≠ 0) :
    ∃ M m : ℝ, 0 < M ∧ 0 < m ∧ ∀ y ∈ K,
      DifferentiableAt ℝ Ψ y ∧ ‖jac Ψ y‖ ≤ M ∧ m ≤ |(jac Ψ y).det| := by
  have derivative : ContinuousOn (fderiv ℝ Ψ) V := hΨ.continuousOn_fderiv_of_isOpen hV le_rfl
  have matrix : ContinuousOn (jac Ψ) K :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).continuous.comp_continuousOn
        ((derivative.mono hKV).clm_apply continuousOn_const)
  have determinant : ContinuousOn (fun y => (jac Ψ y).det) K :=
    (Continuous.matrix_det continuous_id).comp_continuousOn matrix
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn matrix
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (determinant.inv₀ hdet)
  refine ⟨max M 1, (max N 1)⁻¹, by positivity, by positivity, fun y hy => ⟨?_, ?_, ?_⟩⟩
  · exact (hΨ.contDiffAt (hV.mem_nhds (hKV hy))).differentiableAt one_ne_zero
  · exact (hM y hy).trans (le_max_left _ _)
  · have bound := (hN y hy).trans (le_max_left N 1)
    rw [Pi.inv_apply, norm_inv, Real.norm_eq_abs] at bound
    exact inv_le_of_inv_le₀ (abs_pos.2 (hdet y hy)) bound

/-- Proposition 4.1, Step 4, with the hypotheses of the text. The source chart `Φ` is
continuously differentiable and bi-Lipschitz on the open box. The target chart `Ψ` is
continuously differentiable near a compact set `K` that contains the image of the box, and
its derivative is invertible on `K`. Then the integral of `singularDensity p s (jac Y z)`
on the image of the box is finite. This estimate uses the absolute determinant. -/
theorem sector_bilipschitz_chart_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s)
    (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ p * (1 - b) < 1 ∧ s * (2 * b - 1) < 1 ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ θ₀ θ₁ τ₀ τ₁ L L' : ℝ, 0 ≤ L → 0 < L' →
      ∀ (Φ Ψ Y : Space 3 → Space 3) (V K : Set (Space 3)),
        ContDiffOn ℝ 1 Φ (sectorBox R θ₀ θ₁ τ₀ τ₁) →
        (∀ y ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, ∀ z ∈ sectorBox R θ₀ θ₁ τ₀ τ₁,
          dist (Φ y) (Φ z) ≤ L * dist y z ∧ dist y z ≤ L' * dist (Φ y) (Φ z)) →
        IsOpen V → IsCompact K → K ⊆ V → ContDiffOn ℝ 1 Ψ V →
        (∀ y ∈ K, (jac Ψ y).det ≠ 0) → MapsTo (sectorMap b) (sectorBox R θ₀ θ₁ τ₀ τ₁) K →
        (∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, Y (Φ x) = Ψ (sectorMap b x)) →
        IntegrableOn (fun z => ‖jac Y z‖ ^ p + ‖cof (jac Y z)‖ ^ p + |(jac Y z).det| ^ (-s))
          (Φ '' sectorBox R θ₀ θ₁ τ₀ τ₁) ∧
        ∫⁻ z in Φ '' sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal
          (‖jac Y z‖ ^ p + ‖cof (jac Y z)‖ ^ p + |(jac Y z).det| ^ (-s)) < ⊤ := by
  obtain ⟨b, hhalf, hb1, hpb, hsb, henergy⟩ := sector_chart_image_energy hp hs hr
  refine ⟨b, hhalf, hb1, hpb, hsb, ?_⟩
  intro R hR hR1 θ₀ θ₁ τ₀ τ₁ L L' hL hL' Φ Ψ Y V K hΦ hlip hV hK hKV hΨ hdet hmaps hY
  have hD := isOpen_sectorBox R θ₀ θ₁ τ₀ τ₁
  obtain ⟨M, m, hM, hm, target⟩ := exists_chart_bounds_of_isCompact hV hK hKV hΨ hdet
  have source (x : Space 3) (hx : x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁) :=
    chart_bounds_of_bilipschitz hD hx
      ((hΦ.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero) hL hL'
      (fun y hy z hz => (hlip y hy z hz).1) (fun y hy z hz => (hlip y hy z hz).2)
  have injective : InjOn Φ (sectorBox R θ₀ θ₁ τ₀ τ₁) := fun y hy z hz equal => by
    have bound := (hlip y hy z hz).2
    rw [equal, dist_self, mul_zero] at bound
    exact dist_le_zero.1 bound
  exact henergy R hR hR1 θ₀ θ₁ τ₀ τ₁ (max (Real.sqrt 3 * L) M)
    (min ((Real.sqrt 3 * L') ^ 3)⁻¹ m) (lt_max_of_lt_right hM)
    (lt_min (by positivity) hm) Φ Ψ Y hΦ injective
    (fun x hx => ⟨(source x hx).1.trans (le_max_left _ _),
      (min_le_left _ _).trans (source x hx).2⟩)
    (fun x hx => ⟨(target _ (hmaps hx)).1, (target _ (hmaps hx)).2.1.trans (le_max_right _ _),
      (min_le_right _ _).trans (target _ (hmaps hx)).2.2⟩) hY

end Elastic
