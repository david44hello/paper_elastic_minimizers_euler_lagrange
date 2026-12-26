-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.ModelGrowth
public import Elastic.ModelStress

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### Derivatives in the directions `H * A` and `A * H`

These are the derivatives at `τ = 0` along `(1 + τ H) * A` and `A * (1 + τ H)`. The derivative
of `cof` at `1` in the direction `H` is `tr H • 1 - Hᵀ`. -/

theorem cofEntryDeriv_left (A H : Mat 3) (k l : Fin 3) :
    cofEntryDeriv A k l (H * A) = H.trace * cof A k l - (H.transpose * cof A) k l := by
  simp only [cofEntryDeriv_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, cof_cyclic]
  fin_cases k <;> fin_cases l <;>
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

theorem cofEntryDeriv_right (A H : Mat 3) (k l : Fin 3) :
    cofEntryDeriv A k l (A * H) = H.trace * cof A k l - (cof A * H.transpose) k l := by
  simp only [cofEntryDeriv_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.transpose_apply, Fin.sum_univ_three, cof_cyclic]
  fin_cases k <;> fin_cases l <;>
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

theorem pairing_cof_left (A H : Mat 3) : pairing (H * A) (cof A) = H.trace * A.det := by
  simp only [pairing, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.det_fin_three, cof_cyclic]
  simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

theorem pairing_cof_right (A H : Mat 3) : pairing (A * H) (cof A) = H.trace * A.det := by
  simp only [pairing, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
    Matrix.det_fin_three, cof_cyclic]
  simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

/-- A linear functional on matrices is the pairing with its values on the matrix units. -/
theorem linear_eq_pairing (L : Mat 3 →L[ℝ] ℝ) (X : Mat 3) :
    L X = pairing X (Matrix.of fun i j => L (Matrix.single i j 1)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, pairing, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have unit : (Matrix.single i j (X i j) : Mat 3) = X i j • Matrix.single i j 1 := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [unit, map_smul, smul_eq_mul]

/-- Pairing with the stress evaluates the real density's `fderiv` on X. -/
theorem pairing_stress (W : Density 3) (A X : Mat 3) :
    pairing X (stress W A) = fderiv ℝ (fun B => (W B).toReal) A X :=
  (linear_eq_pairing _ X).symm

/-! ### Entries of the two products -/

theorem mul_transpose_entry (S A : Mat 3) (i j : Fin 3) :
    (S * A.transpose) i j = pairing (Matrix.single i j 1 * A) S := by
  simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem transpose_mul_entry (S A : Mat 3) (i j : Fin 3) :
    (A.transpose * S) i j = pairing (A * Matrix.single i j 1) S := by
  simp only [pairing, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    Matrix.single_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem abs_trace_single_le (i j : Fin 3) : |(Matrix.single i j (1 : ℝ) : Mat 3).trace| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace]

theorem abs_single_mul_le (A : Mat 3) (i j k l : Fin 3) :
    |((Matrix.single i j (1 : ℝ) : Mat 3) * A) k l| ≤ ‖A‖ := by
  by_cases h : k = i
  · subst h
    simpa using mat_entry_le A j l
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, abs_zero]
    exact norm_nonneg A

theorem abs_mul_single_le (A : Mat 3) (i j k l : Fin 3) :
    |(A * (Matrix.single i j (1 : ℝ) : Mat 3)) k l| ≤ ‖A‖ := by
  by_cases h : l = j
  · subst h
    simpa using mat_entry_le A k i
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, abs_zero]
    exact norm_nonneg A

theorem cofEntryDeriv_left_le (A : Mat 3) (i j k l : Fin 3) :
    |cofEntryDeriv A k l (Matrix.single i j 1 * A)| ≤ 2 * ‖cof A‖ := by
  rw [cofEntryDeriv_left, Matrix.transpose_single]
  have first : |(Matrix.single i j (1 : ℝ) : Mat 3).trace * cof A k l| ≤ ‖cof A‖ := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_trace_single_le i j) (mat_entry_le (cof A) k l) (abs_nonneg _)
      zero_le_one
  have second := abs_single_mul_le (cof A) j i k l
  exact (abs_sub _ _).trans (by linarith)

theorem cofEntryDeriv_right_le (A : Mat 3) (i j k l : Fin 3) :
    |cofEntryDeriv A k l (A * Matrix.single i j 1)| ≤ 2 * ‖cof A‖ := by
  rw [cofEntryDeriv_right, Matrix.transpose_single]
  have first : |(Matrix.single i j (1 : ℝ) : Mat 3).trace * cof A k l| ≤ ‖cof A‖ := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_trace_single_le i j) (mat_entry_le (cof A) k l) (abs_nonneg _)
      zero_le_one
  have second := abs_mul_single_le (cof A) j i k l
  exact (abs_sub _ _).trans (by linarith)

/-! ### The bound in one direction -/

/-- Under the displayed relative bounds on X and the directional changes of
cofactor and determinant, the stress pairing is at most (18p+s)(1+W(A)) in modulus. -/
theorem model_deriv_le (withCof : Bool) {p s : ℝ} (hp : 3 < p) (hs : 0 < s) {A : Mat 3}
    (hd : 0 < A.det) (X : Mat 3) (hX : ∀ k l, |X k l| ≤ ‖A‖)
    (hcof : ∀ k l, |cofEntryDeriv A k l X| ≤ 2 * ‖cof A‖)
    (hdet : |pairing X (cof A)| ≤ A.det) :
    |pairing X (stress (modelEnergy withCof p s) A)| ≤
      (18 * p + s) * (1 + (modelEnergy withCof p s A).toReal) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨L1, h1, b1⟩ := normPow_deriv (p := p) (by linarith) (fun B => B)
    matEntry A (fun k l => matEntry_hasFDerivAt k l A)
  obtain ⟨L2, h2, b2⟩ := normPow_deriv (p := p) (by linarith) cof
    (cofEntryDeriv A) A (cofEntry_hasFDerivAt A)
  obtain ⟨D, hD, bD⟩ := det_deriv A
  have h3 := hD.rpow_const (p := -s) (Or.inl hd.ne')
  have h2' : HasFDerivAt (fun B : Mat 3 => if withCof then ‖cof B‖ ^ p else 0)
      (if withCof then L2 else 0) A := by
    cases withCof
    · simpa using hasFDerivAt_const (0 : ℝ) A
    · simpa using h2
  have total := (h1.add h2').add h3
  have heq : (fun B => (modelEnergy withCof p s B).toReal) =ᶠ[𝓝 A]
      fun B : Mat 3 => ‖B‖ ^ p + (if withCof then ‖cof B‖ ^ p else 0) + B.det ^ (-s) := by
    have hcont : Continuous (fun B : Mat 3 => B.det) := continuous_id.matrix_det
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with B hB
    exact toReal_modelEnergy withCof p s hB
  have hderiv := (total.congr_of_eventuallyEq heq).fderiv
  have formula : pairing X (stress (modelEnergy withCof p s) A) =
      L1 X + (if withCof then L2 else 0) X + (-s * A.det ^ (-s - 1)) * D X := by
    rw [pairing_stress]
    exact congrArg (fun K : Mat 3 →L[ℝ] ℝ => K X) hderiv
  have power {x : ℝ} (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
    rw [← Real.rpow_add_one' hx (by linarith)]
    congr 1
    ring
  have e1 : |L1 X| ≤ 9 * p * ‖A‖ ^ p := by
    have := b1 X ‖A‖ hX
    rwa [power (norm_nonneg A)] at this
  have e2 : |(if withCof then L2 else 0) X| ≤
      18 * p * (if withCof then ‖cof A‖ ^ p else 0) := by
    cases withCof
    · simp
    · have := b2 X (2 * ‖cof A‖) hcof
      simp only [ite_true]
      calc |L2 X| ≤ 9 * p * (‖cof A‖ ^ (p - 1) * (2 * ‖cof A‖)) := this
        _ = 18 * p * (‖cof A‖ ^ (p - 1) * ‖cof A‖) := by ring
        _ = 18 * p * ‖cof A‖ ^ p := by rw [power (norm_nonneg (cof A))]
  have e3 : |(-s * A.det ^ (-s - 1)) * D X| ≤ s * A.det ^ (-s) := by
    have hDX : D X = pairing X (cof A) := by
      rw [linear_eq_pairing D X]
      congr 1
      ext i j
      exact bD i j
    have hpow : A.det ^ (-s - 1) * A.det = A.det ^ (-s) := by
      rw [← Real.rpow_add_one hd.ne']
      congr 1
      ring
    have hnn : 0 ≤ s * A.det ^ (-s - 1) := by positivity
    rw [hDX, abs_mul, neg_mul, abs_neg, abs_of_nonneg hnn]
    calc s * A.det ^ (-s - 1) * |pairing X (cof A)| ≤ s * A.det ^ (-s - 1) * A.det := by gcongr
      _ = s * A.det ^ (-s) := by rw [mul_assoc, hpow]
  have ha : 0 ≤ ‖A‖ ^ p := by positivity
  have hc := cofTerm_nonneg withCof p (cof A)
  have ht : 0 ≤ A.det ^ (-s) := by positivity
  rw [formula, toReal_modelEnergy withCof p s hd, modelReal]
  refine (abs_add_le _ _).trans ?_
  have split := abs_add_le (L1 X) ((if withCof then L2 else 0) X)
  generalize (if withCof then ‖cof A‖ ^ p else 0 : ℝ) = c at e2 hc ⊢
  have t1 := mul_nonneg hp0.le ha
  have t2 := mul_nonneg hp0.le ht
  have t3 := mul_nonneg hs.le ha
  have t4 := mul_nonneg hs.le hc
  nlinarith

/-! ### The two stress products -/

/-- Both model energies satisfy the two bounds `|DW(A) Aᵀ| ≤ K (1 + W(A))` and
`|Aᵀ DW(A)| ≤ K (1 + W(A))`. -/
theorem model_stress_products (withCof : Bool) (p s : ℝ) (hp : 3 < p) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ A : Mat 3, 0 < A.det →
      ‖stress (modelEnergy withCof p s) A * A.transpose‖ ≤
        K * (1 + (modelEnergy withCof p s A).toReal) ∧
      ‖A.transpose * stress (modelEnergy withCof p s) A‖ ≤
        K * (1 + (modelEnergy withCof p s A).toReal) := by
  refine ⟨3 * (18 * p + s), by linarith, fun A hd => ?_⟩
  have hW : 0 ≤ (modelEnergy withCof p s A).toReal := ENNReal.toReal_nonneg
  have hK : 0 ≤ (18 * p + s) * (1 + (modelEnergy withCof p s A).toReal) :=
    mul_nonneg (by linarith) (by linarith)
  have trace_det (i j : Fin 3) :
      |(Matrix.single i j (1 : ℝ) : Mat 3).trace * A.det| ≤ A.det := by
    rw [abs_mul, abs_of_pos hd]
    simpa using mul_le_mul_of_nonneg_right (abs_trace_single_le i j) hd.le
  constructor
  · rw [mul_assoc 3]
    refine mat_norm_le _ hK fun i j => ?_
    rw [mul_transpose_entry]
    refine model_deriv_le withCof hp hs hd _ (abs_single_mul_le A i j)
      (cofEntryDeriv_left_le A i j) ?_
    rw [pairing_cof_left]
    exact trace_det i j
  · rw [mul_assoc 3]
    refine mat_norm_le _ hK fun i j => ?_
    rw [transpose_mul_entry]
    refine model_deriv_le withCof hp hs hd _ (abs_mul_single_le A i j)
      (cofEntryDeriv_right_le A i j) ?_
    rw [pairing_cof_right]
    exact trace_det i j

end Elastic
