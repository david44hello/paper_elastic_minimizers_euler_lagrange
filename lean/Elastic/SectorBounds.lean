-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.RadialEnergy

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The inside-out map in the sector coordinates `(ρ, θ, τ)`. -/
def sectorMap (b : ℝ) (x : Space 3) : Space 3 :=
  !₂[x 0 ^ b * Real.cos (x 1), -(x 0 ^ b * Real.sin (x 1)), x 2]

/-- Formula for the derivative matrix of `sectorMap` where `x 0 > 0`. -/
def sectorMatrix (b : ℝ) (x : Space 3) : Mat 3 :=
  !![b * x 0 ^ (b - 1) * Real.cos (x 1), -(x 0 ^ b * Real.sin (x 1)), 0;
     -(b * x 0 ^ (b - 1) * Real.sin (x 1)), -(x 0 ^ b * Real.cos (x 1)), 0;
     0, 0, 1]

/-- The coordinate box `(0,R) × (θ₀,θ₁) × (τ₀,τ₁)`. -/
def sectorBox (R θ₀ θ₁ τ₀ τ₁ : ℝ) : Set (Space 3) :=
  {x | x 0 ∈ Ioo 0 R ∧ x 1 ∈ Ioo θ₀ θ₁ ∧ x 2 ∈ Ioo τ₀ τ₁}

theorem toEuclideanLin_coord (A : Mat 3) (v : Space 3) (i : Fin 3) :
    Matrix.toEuclideanLin A v i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 := by
  change (A.mulVec v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem hasFDerivAt_sectorMap (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    HasFDerivAt (sectorMap b)
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (sectorMatrix b x))) x := by
  have coord (i : Fin 3) : HasFDerivAt (fun y : Space 3 => y i)
      (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).hasFDerivAt
  have power : HasFDerivAt (fun y : Space 3 => y 0 ^ b)
      ((b * x 0 ^ (b - 1)) • (EuclideanSpace.proj 0 : Space 3 →L[ℝ] ℝ)) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => r ^ b) x
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne')) (coord 0)
  have cosine := (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (coord 1)
  have sine := (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (coord 1)
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (power.mul cosine).congr_fderiv ?_
    ext v
    simp [sectorMatrix, toEuclideanLin_coord]
    ring
  · refine (power.mul sine).neg.congr_fderiv ?_
    ext v
    simp [sectorMatrix, toEuclideanLin_coord]
    ring
  · refine (coord 2).congr_fderiv ?_
    ext v
    simp [sectorMatrix, toEuclideanLin_coord]

theorem jac_sectorMap (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    jac (sectorMap b) x = sectorMatrix b x := by
  ext i j
  simp only [jac, Matrix.of_apply, (hasFDerivAt_sectorMap b hx).fderiv, basisVec]
  rw [LinearMap.coe_toContinuousLinearMap', toEuclideanLin_coord]
  fin_cases j <;> simp

theorem det_sectorMatrix (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    (sectorMatrix b x).det = -(b * x 0 ^ (2 * b - 1)) := by
  have hpow : x 0 ^ (2 * b - 1) = x 0 ^ (b - 1) * x 0 ^ b := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [hpow, Matrix.det_fin_three]
  simp [sectorMatrix]
  linear_combination (-(b * x 0 ^ (b - 1) * x 0 ^ b)) * Real.sin_sq_add_cos_sq (x 1)

theorem cof_sectorMatrix (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    cof (sectorMatrix b x) =
      !![-(x 0 ^ b * Real.cos (x 1)), b * x 0 ^ (b - 1) * Real.sin (x 1), 0;
         x 0 ^ b * Real.sin (x 1), b * x 0 ^ (b - 1) * Real.cos (x 1), 0;
         0, 0, -(b * x 0 ^ (2 * b - 1))] := by
  have hdet := det_sectorMatrix b hx
  rw [Matrix.det_fin_three] at hdet
  simp [sectorMatrix] at hdet
  rw [cof, Matrix.adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sectorMatrix]
  linear_combination hdet

/-- The determinant with its sign. The coordinates on the source reverse
the orientation, which accounts for the minus sign. -/
theorem det_jac_sectorMap (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    (jac (sectorMap b) x).det = -(b * x 0 ^ (2 * b - 1)) := by
  rw [jac_sectorMap b hx, det_sectorMatrix b hx]

theorem abs_det_jac_sectorMap {b : ℝ} (hb : 0 < b) {x : Space 3} (hx : 0 < x 0) :
    |(jac (sectorMap b) x).det| = b * x 0 ^ (2 * b - 1) := by
  rw [det_jac_sectorMap b hx, abs_neg, abs_of_pos]
  positivity

theorem frobenius_norm_eq_sqrt (A : Mat 3) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sqrt_eq_rpow]

/-- The Frobenius norm of `sectorMatrix` is the square root of the displayed sum. -/
theorem norm_sectorMatrix (b : ℝ) (x : Space 3) :
    ‖sectorMatrix b x‖ = Real.sqrt ((b * x 0 ^ (b - 1)) ^ 2 + (x 0 ^ b) ^ 2 + 1) := by
  rw [frobenius_norm_eq_sqrt]
  congr 1
  simp [sectorMatrix, Fin.sum_univ_three]
  linear_combination ((b * x 0 ^ (b - 1)) ^ 2 + (x 0 ^ b) ^ 2) * Real.sin_sq_add_cos_sq (x 1)

theorem norm_cof_sectorMatrix (b : ℝ) {x : Space 3} (hx : 0 < x 0) :
    ‖cof (sectorMatrix b x)‖ =
      Real.sqrt ((b * x 0 ^ (b - 1)) ^ 2 + (x 0 ^ b) ^ 2 + (b * x 0 ^ (2 * b - 1)) ^ 2) := by
  rw [frobenius_norm_eq_sqrt, cof_sectorMatrix b hx]
  congr 1
  simp [Fin.sum_univ_three]
  linear_combination ((b * x 0 ^ (b - 1)) ^ 2 + (x 0 ^ b) ^ 2) * Real.sin_sq_add_cos_sq (x 1)

theorem sqrt_three_squares_le {u v w t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hut : u ≤ t) (hvt : v ≤ t) (hwt : w ≤ t) :
    Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) ≤ Real.sqrt 3 * t := by
  have ht : 0 ≤ t := hu.trans hut
  calc
    Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) ≤ Real.sqrt (3 * t ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [pow_le_pow_left₀ hu hut 2, pow_le_pow_left₀ hv hvt 2, pow_le_pow_left₀ hw hwt 2]
    _ = Real.sqrt 3 * t := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ht]

/-- The derivative is at most `√3 ρ^(b-1)` for `0 < ρ ≤ 1`. -/
theorem norm_jac_sectorMap_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {x : Space 3}
    (hx : 0 < x 0) (hx1 : x 0 ≤ 1) :
    ‖jac (sectorMap b) x‖ ≤ Real.sqrt 3 * x 0 ^ (b - 1) := by
  have hpos : 0 < x 0 ^ (b - 1) := Real.rpow_pos_of_pos hx _
  have h1 : b * x 0 ^ (b - 1) ≤ x 0 ^ (b - 1) := mul_le_of_le_one_left hpos.le hb1.le
  have h2 : x 0 ^ b ≤ x 0 ^ (b - 1) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have h3 : (1 : ℝ) ≤ x 0 ^ (b - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (by linarith)
  rw [jac_sectorMap b hx, norm_sectorMatrix]
  simpa using sqrt_three_squares_le (by positivity) (by positivity) zero_le_one h1 h2 h3

/-- The cofactor is at most `√3 ρ^(b-1)` for `0 < ρ ≤ 1`. -/
theorem norm_cof_jac_sectorMap_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {x : Space 3}
    (hx : 0 < x 0) (hx1 : x 0 ≤ 1) :
    ‖cof (jac (sectorMap b) x)‖ ≤ Real.sqrt 3 * x 0 ^ (b - 1) := by
  have hpos : 0 < x 0 ^ (b - 1) := Real.rpow_pos_of_pos hx _
  have h1 : b * x 0 ^ (b - 1) ≤ x 0 ^ (b - 1) := mul_le_of_le_one_left hpos.le hb1.le
  have h2 : x 0 ^ b ≤ x 0 ^ (b - 1) := Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith)
  have h3 : b * x 0 ^ (2 * b - 1) ≤ x 0 ^ (b - 1) :=
    (mul_le_of_le_one_left (by positivity) hb1.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith))
  rw [jac_sectorMap b hx, norm_cof_sectorMatrix b hx]
  exact sqrt_three_squares_le (by positivity) (by positivity) (by positivity) h1 h2 h3

theorem isOpen_sectorBox (R θ₀ θ₁ τ₀ τ₁ : ℝ) : IsOpen (sectorBox R θ₀ θ₁ τ₀ τ₁) := by
  have coord (i : Fin 3) : Continuous (fun x : Space 3 => x i) := by fun_prop
  exact (isOpen_Ioo.preimage (coord 0)).inter
    ((isOpen_Ioo.preimage (coord 1)).inter (isOpen_Ioo.preimage (coord 2)))

/-- A function of `ρ` alone is integrable on the box if it is integrable on `(0,R)`. -/
theorem integrableOn_sectorBox_radial {f : ℝ → ℝ} {R : ℝ} (hf : IntegrableOn f (Ioo 0 R))
    (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    IntegrableOn (fun x : Space 3 => f (x 0)) (sectorBox R θ₀ θ₁ τ₀ τ₁) := by
  let sides : Fin 3 → Set ℝ := ![Ioo 0 R, Ioo θ₀ θ₁, Ioo τ₀ τ₁]
  have finite_side : ∀ i, IsFiniteMeasure ((volume : Measure ℝ).restrict (sides i)) := by
    intro i
    fin_cases i
    · exact inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo 0 R)))
    · exact inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo θ₀ θ₁)))
    · exact inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo τ₀ τ₁)))
  have product : IntegrableOn (fun y : Fin 3 → ℝ => f (y 0)) (univ.pi sides) := by
    rw [IntegrableOn, volume_pi, Measure.restrict_pi_pi]
    exact integrable_comp_eval (X := fun _ : Fin 3 => ℝ)
      (μ := fun i => (volume : Measure ℝ).restrict (sides i)) (i := (0 : Fin 3)) (f := f) hf
  have box_eq : sectorBox R θ₀ θ₁ τ₀ τ₁ =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (univ.pi sides) := by
    ext x
    simp [sectorBox, sides, Fin.forall_fin_succ]
  rw [box_eq]
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _)).2 product

theorem continuousOn_sectorMatrix (b : ℝ) :
    ContinuousOn (sectorMatrix b) {x : Space 3 | 0 < x 0} := by
  have coord (i : Fin 3) : ContinuousOn (fun x : Space 3 => x i) {x : Space 3 | 0 < x 0} := by
    fun_prop
  have power (a : ℝ) : ContinuousOn (fun x : Space 3 => x 0 ^ a) {x : Space 3 | 0 < x 0} :=
    (coord 0).rpow_const fun x hx => Or.inl (ne_of_gt hx)
  have cosine := Real.continuous_cos.comp_continuousOn (coord 1)
  have sine := Real.continuous_sin.comp_continuousOn (coord 1)
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · exact (continuousOn_const.mul (power (b - 1))).mul cosine
  · exact ((power b).mul sine).neg
  · exact continuousOn_const
  · exact ((continuousOn_const.mul (power (b - 1))).mul sine).neg
  · exact ((power b).mul cosine).neg
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const

theorem continuousOn_jac_sectorMap (b : ℝ) :
    ContinuousOn (jac (sectorMap b)) {x : Space 3 | 0 < x 0} :=
  (continuousOn_sectorMatrix b).congr fun _ hx => jac_sectorMap b hx

theorem sectorBox_subset_pos (R θ₀ θ₁ τ₀ τ₁ : ℝ) :
    sectorBox R θ₀ θ₁ τ₀ τ₁ ⊆ {x : Space 3 | 0 < x 0} := fun _ hx => hx.1.1

/-- A continuous matrix field on the box bounded by `√3 ρ^(b-1)` has an integrable
`p`-th power when `p (1 - b) < 1`. -/
theorem integrableOn_norm_rpow_of_le {p b R θ₀ θ₁ τ₀ τ₁ : ℝ} (hp : 0 ≤ p)
    (hpb : p * (1 - b) < 1) (hR : 0 < R) {G : Space 3 → Mat 3}
    (hG : ContinuousOn G (sectorBox R θ₀ θ₁ τ₀ τ₁))
    (bound : ∀ x ∈ sectorBox R θ₀ θ₁ τ₀ τ₁, ‖G x‖ ≤ Real.sqrt 3 * x 0 ^ (b - 1)) :
    IntegrableOn (fun x => ‖G x‖ ^ p) (sectorBox R θ₀ θ₁ τ₀ τ₁) := by
  have hbox := (isOpen_sectorBox R θ₀ θ₁ τ₀ τ₁).measurableSet
  have majorant := (integrableOn_sectorBox_radial (integrableOn_stretch_rpow hpb hR)
    θ₀ θ₁ τ₀ τ₁).const_mul (Real.sqrt 3 ^ p)
  refine Integrable.mono' majorant
    ((hG.norm.rpow_const fun _ _ => Or.inr hp).aestronglyMeasurable hbox) ?_
  filter_upwards [ae_restrict_mem hbox] with x hx
  have hpos : 0 < x 0 := hx.1.1
  rw [Real.norm_of_nonneg (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (norm_nonneg _) (bound x hx) hp

theorem integrableOn_norm_jac_sectorMap {p b R : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b < 1)
    (hpb : p * (1 - b) < 1) (hR : 0 < R) (hR1 : R ≤ 1) (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    IntegrableOn (fun x => ‖jac (sectorMap b) x‖ ^ p) (sectorBox R θ₀ θ₁ τ₀ τ₁) :=
  integrableOn_norm_rpow_of_le hp hpb hR
    ((continuousOn_jac_sectorMap b).mono (sectorBox_subset_pos R θ₀ θ₁ τ₀ τ₁))
    fun _ hx => norm_jac_sectorMap_le hb hb1 hx.1.1 (hx.1.2.le.trans hR1)

theorem continuous_cof : Continuous (cof : Mat 3 → Mat 3) :=
  (Continuous.matrix_adjugate continuous_id).matrix_transpose

theorem integrableOn_norm_cof_jac_sectorMap {p b R : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b < 1)
    (hpb : p * (1 - b) < 1) (hR : 0 < R) (hR1 : R ≤ 1) (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    IntegrableOn (fun x => ‖cof (jac (sectorMap b) x)‖ ^ p) (sectorBox R θ₀ θ₁ τ₀ τ₁) :=
  integrableOn_norm_rpow_of_le hp hpb hR
    (continuous_cof.comp_continuousOn
      ((continuousOn_jac_sectorMap b).mono (sectorBox_subset_pos R θ₀ θ₁ τ₀ τ₁)))
    fun _ hx => norm_cof_jac_sectorMap_le hb hb1 hx.1.1 (hx.1.2.le.trans hR1)

theorem integrableOn_abs_det_jac_sectorMap {s b R : ℝ} (hb : 0 < b)
    (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    IntegrableOn (fun x => |(jac (sectorMap b) x).det| ^ (-s)) (sectorBox R θ₀ θ₁ τ₀ τ₁) := by
  have radial := (integrableOn_sectorBox_radial (integrableOn_det_rpow hsb hR)
    θ₀ θ₁ τ₀ τ₁).const_mul (b ^ (-s))
  refine IntegrableOn.congr_fun radial (fun x hx => ?_)
    (isOpen_sectorBox R θ₀ θ₁ τ₀ τ₁).measurableSet
  have hpos : 0 < x 0 := hx.1.1
  change b ^ (-s) * (x 0 ^ (2 * b - 1)) ^ (-s) = |(jac (sectorMap b) x).det| ^ (-s)
  rw [abs_det_jac_sectorMap hb hpos, Real.mul_rpow hb.le (by positivity)]

/-- The three singular terms of the energy are integrable on the coordinate box. -/
theorem integrableOn_sector_energy {p s b R : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b < 1)
    (hpb : p * (1 - b) < 1) (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    IntegrableOn (fun x => ‖jac (sectorMap b) x‖ ^ p + ‖cof (jac (sectorMap b) x)‖ ^ p +
      |(jac (sectorMap b) x).det| ^ (-s)) (sectorBox R θ₀ θ₁ τ₀ τ₁) :=
  ((integrableOn_norm_jac_sectorMap hp hb hb1 hpb hR hR1 θ₀ θ₁ τ₀ τ₁).add
    (integrableOn_norm_cof_jac_sectorMap hp hb hb1 hpb hR hR1 θ₀ θ₁ τ₀ τ₁)).add
    (integrableOn_abs_det_jac_sectorMap hb hsb hR θ₀ θ₁ τ₀ τ₁)

theorem lintegral_sector_energy_lt_top {p s b R : ℝ} (hp : 0 ≤ p) (hb : 0 < b) (hb1 : b < 1)
    (hpb : p * (1 - b) < 1) (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (θ₀ θ₁ τ₀ τ₁ : ℝ) :
    ∫⁻ x in sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal (‖jac (sectorMap b) x‖ ^ p +
      ‖cof (jac (sectorMap b) x)‖ ^ p + |(jac (sectorMap b) x).det| ^ (-s)) < ⊤ :=
  (integrableOn_sector_energy hp hb hb1 hpb hsb hR hR1 θ₀ θ₁ τ₀ τ₁).lintegral_lt_top

/-- The box estimate in Proposition 4.1, Step 4. One exponent `b` serves all boxes
`(0,R) × (θ₀,θ₁) × (τ₀,τ₁)` with `0 < R ≤ 1`. -/
theorem sector_box_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s) (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ p * (1 - b) < 1 ∧ s * (2 * b - 1) < 1 ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ θ₀ θ₁ τ₀ τ₁ : ℝ,
        IntegrableOn (fun x => ‖jac (sectorMap b) x‖ ^ p + ‖cof (jac (sectorMap b) x)‖ ^ p +
          |(jac (sectorMap b) x).det| ^ (-s)) (sectorBox R θ₀ θ₁ τ₀ τ₁) ∧
        ∫⁻ x in sectorBox R θ₀ θ₁ τ₀ τ₁, ENNReal.ofReal (‖jac (sectorMap b) x‖ ^ p +
          ‖cof (jac (sectorMap b) x)‖ ^ p + |(jac (sectorMap b) x).det| ^ (-s)) < ⊤ := by
  obtain ⟨b, hb, hb1, hhalf, hpb, hsb, -⟩ := sector_energy hp hs hr
  have hp0 : 0 ≤ p := by linarith
  exact ⟨b, hhalf, hb1, hpb, hsb, fun R hR hR1 θ₀ θ₁ τ₀ τ₁ =>
    ⟨integrableOn_sector_energy hp0 hb hb1 hpb hsb hR hR1 θ₀ θ₁ τ₀ τ₁,
      lintegral_sector_energy_lt_top hp0 hb hb1 hpb hsb hR hR1 θ₀ θ₁ τ₀ τ₁⟩⟩

end Elastic
