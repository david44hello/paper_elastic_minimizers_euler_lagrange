-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Models

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- Evaluation of one entry of a `3 × 3` matrix. -/
def matEntry (i j : Fin 3) : Mat 3 →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp] theorem matEntry_apply (i j : Fin 3) (A : Mat 3) : matEntry i j A = A i j := rfl

theorem matEntry_hasFDerivAt (i j : Fin 3) (A : Mat 3) :
    HasFDerivAt (fun B : Mat 3 => B i j) (matEntry i j) A :=
  (matEntry i j).hasFDerivAt

theorem mat_norm_sq (A : Mat 3) : ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

theorem mat_entry_le (A : Mat 3) (i j : Fin 3) : |A i j| ≤ ‖A‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg A)
  rw [mat_norm_sq]
  exact (Finset.single_le_sum (f := fun l => A i l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, A k l ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem mat_norm_le (M : Mat 3) {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j, |M i j| ≤ K) :
    ‖M‖ ≤ 3 * K := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mat_norm_sq]
  calc ∑ i, ∑ j, M i j ^ 2 ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, K ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          sq_le_sq.mpr ((h i j).trans (le_abs_self K))
    _ = (3 * K) ^ 2 := by simp; ring

/-- The derivative of `‖F‖ ^ p` for a matrix-valued map `F` with differentiable entries. -/
theorem normPow_deriv {p : ℝ} (hp : 2 < p) (F : Mat 3 → Mat 3)
    (F' : Fin 3 → Fin 3 → Mat 3 →L[ℝ] ℝ) (A : Mat 3)
    (hF : ∀ k l, HasFDerivAt (fun B => F B k l) (F' k l) A) :
    ∃ L : Mat 3 →L[ℝ] ℝ, HasFDerivAt (fun B => ‖F B‖ ^ p) L A ∧
      ∀ (X : Mat 3) (K : ℝ), (∀ k l, |F' k l X| ≤ K) →
        |L X| ≤ 9 * p * (‖F A‖ ^ (p - 1) * K) := by
  obtain ⟨S, hsq, hS⟩ : ∃ S : Mat 3 →L[ℝ] ℝ, HasFDerivAt (fun B => ‖F B‖ ^ 2) S A ∧
      ∀ X, S X = ∑ k, ∑ l, 2 * F A k l * F' k l X := by
    have heq : (fun B => ‖F B‖ ^ 2) = fun B => ∑ k, ∑ l, F B k l ^ 2 :=
      funext fun B => mat_norm_sq (F B)
    rw [heq]
    refine ⟨∑ k, ∑ l, (2 * F A k l) • F' k l, ?_, fun X => ?_⟩
    · refine HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => ?_
      refine ((hF k l).pow 2).congr_fderiv ?_
      congr 1
      simp
    · simp only [Fin.sum_univ_three]
      rfl
  have h := hsq.rpow_const (p := p / 2) (Or.inr (by linarith))
  have hfun : (fun B => (‖F B‖ ^ 2) ^ (p / 2)) = fun B => ‖F B‖ ^ p := by
    funext B
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [hfun] at h
  refine ⟨_, h, fun X K hK => ?_⟩
  have hpow : (‖F A‖ ^ 2) ^ (p / 2 - 1) = ‖F A‖ ^ (p - 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hone : ‖F A‖ ^ (p - 1) = ‖F A‖ ^ (p - 2) * ‖F A‖ := by
    rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith)]
    congr 1
    ring
  have hsum : |∑ k, ∑ l, 2 * F A k l * F' k l X| ≤ 18 * (‖F A‖ * K) := by
    calc |∑ k, ∑ l, 2 * F A k l * F' k l X|
        ≤ ∑ k, ∑ l, |2 * F A k l * F' k l X| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, 2 * (‖F A‖ * K) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [mul_assoc, abs_mul, abs_mul, abs_two]
          have := mul_le_mul (mat_entry_le (F A) k l) (hK k l) (abs_nonneg _) (norm_nonneg _)
          linarith
      _ = 18 * (‖F A‖ * K) := by simp; ring
  change |(p / 2 * (‖F A‖ ^ 2) ^ (p / 2 - 1)) * S X| ≤ _
  rw [hpow, hS, abs_mul, abs_of_nonneg (by positivity : 0 ≤ p / 2 * ‖F A‖ ^ (p - 2)), hone]
  calc p / 2 * ‖F A‖ ^ (p - 2) * |∑ k, ∑ l, 2 * F A k l * F' k l X|
      ≤ p / 2 * ‖F A‖ ^ (p - 2) * (18 * (‖F A‖ * K)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 9 * p * (‖F A‖ ^ (p - 2) * ‖F A‖ * K) := by ring

/-- The cofactors of a `3 × 3` matrix, with cyclic indices. -/
theorem cof_cyclic (B : Mat 3) (k l : Fin 3) :
    cof B k l = B (k + 1) (l + 1) * B (k + 2) (l + 2) - B (k + 1) (l + 2) * B (k + 2) (l + 1) := by
  fin_cases k <;> fin_cases l <;>
    simp [cof, Matrix.adjugate_fin_three, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- The derivative of one cofactor. -/
def cofEntryDeriv (A : Mat 3) (k l : Fin 3) : Mat 3 →L[ℝ] ℝ :=
  (A (k + 1) (l + 1) • matEntry (k + 2) (l + 2) + A (k + 2) (l + 2) • matEntry (k + 1) (l + 1)) -
  (A (k + 1) (l + 2) • matEntry (k + 2) (l + 1) + A (k + 2) (l + 1) • matEntry (k + 1) (l + 2))

theorem cofEntryDeriv_apply (A X : Mat 3) (k l : Fin 3) : cofEntryDeriv A k l X =
    (A (k + 1) (l + 1) * X (k + 2) (l + 2) + A (k + 2) (l + 2) * X (k + 1) (l + 1)) -
    (A (k + 1) (l + 2) * X (k + 2) (l + 1) + A (k + 2) (l + 1) * X (k + 1) (l + 2)) := rfl

theorem cofEntry_hasFDerivAt (A : Mat 3) (k l : Fin 3) :
    HasFDerivAt (fun B => cof B k l) (cofEntryDeriv A k l) A := by
  have heq : (fun B : Mat 3 => cof B k l) = fun B => B (k + 1) (l + 1) * B (k + 2) (l + 2) -
      B (k + 1) (l + 2) * B (k + 2) (l + 1) := funext fun B => cof_cyclic B k l
  rw [heq]
  exact ((matEntry_hasFDerivAt _ _ A).mul (matEntry_hasFDerivAt _ _ A)).sub
    ((matEntry_hasFDerivAt _ _ A).mul (matEntry_hasFDerivAt _ _ A))

theorem abs_single_le (i j k l : Fin 3) : |(Matrix.single i j (1 : ℝ) : Mat 3) k l| ≤ 1 := by
  rw [Matrix.single_apply]
  split_ifs <;> simp

theorem cofEntryDeriv_le (A : Mat 3) (i j k l : Fin 3) :
    |cofEntryDeriv A k l (Matrix.single i j 1)| ≤ 4 * ‖A‖ := by
  have h (a b c d : Fin 3) : |A a b * (Matrix.single i j (1 : ℝ) : Mat 3) c d| ≤ ‖A‖ := by
    rw [abs_mul]
    simpa using mul_le_mul (mat_entry_le A a b) (abs_single_le i j c d) (abs_nonneg _)
      (norm_nonneg A)
  have h1 := abs_le.mp (h (k + 1) (l + 1) (k + 2) (l + 2))
  have h2 := abs_le.mp (h (k + 2) (l + 2) (k + 1) (l + 1))
  have h3 := abs_le.mp (h (k + 1) (l + 2) (k + 2) (l + 1))
  have h4 := abs_le.mp (h (k + 2) (l + 1) (k + 1) (l + 2))
  rw [cofEntryDeriv_apply, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- The directional derivative of the determinant in a matrix unit is a cofactor. -/
theorem det_deriv (A : Mat 3) : ∃ L : Mat 3 →L[ℝ] ℝ,
    HasFDerivAt (fun B : Mat 3 => B.det) L A ∧ ∀ i j, L (Matrix.single i j 1) = cof A i j := by
  have heq : (fun B : Mat 3 => B.det) =
      fun B => B 0 0 * cof B 0 0 + B 0 1 * cof B 0 1 + B 0 2 * cof B 0 2 := by
    funext B
    rw [Matrix.det_fin_three]
    simp [cof, Matrix.adjugate_fin_three]
    ring
  have h := (((matEntry_hasFDerivAt 0 0 A).mul (cofEntry_hasFDerivAt A 0 0)).add
    ((matEntry_hasFDerivAt 0 1 A).mul (cofEntry_hasFDerivAt A 0 1))).add
    ((matEntry_hasFDerivAt 0 2 A).mul (cofEntry_hasFDerivAt A 0 2))
  rw [heq]
  refine ⟨_, h, fun i j => ?_⟩
  let X : Mat 3 := Matrix.single i j 1
  change (A 0 0 * cofEntryDeriv A 0 0 X + cof A 0 0 * X 0 0 +
    (A 0 1 * cofEntryDeriv A 0 1 X + cof A 0 1 * X 0 1)) +
    (A 0 2 * cofEntryDeriv A 0 2 X + cof A 0 2 * X 0 2) = cof A i j
  simp only [cofEntryDeriv_apply]
  dsimp only [X]
  fin_cases i <;> fin_cases j <;>
    simp [cof, Matrix.adjugate_fin_three,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;> ring

/-- The elementary Young-type bound used for the cofactor term. -/
theorem rpow_pred_mul_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    b ^ (p - 1) * a ≤ a ^ p + b ^ p := by
  have key {x : ℝ} (hx : 0 ≤ x) : x ^ (p - 1) * x = x ^ p := by
    rw [← Real.rpow_add_one' hx (by linarith)]
    congr 1
    ring
  rcases le_total a b with hab | hab
  · calc b ^ (p - 1) * a ≤ b ^ (p - 1) * b := by gcongr
      _ = b ^ p := key hb
      _ ≤ a ^ p + b ^ p := by linarith [Real.rpow_nonneg ha p]
  · calc b ^ (p - 1) * a ≤ a ^ (p - 1) * a := by
          have := Real.rpow_le_rpow hb hab (by linarith : 0 ≤ p - 1)
          gcongr
      _ = a ^ p := key ha
      _ ≤ a ^ p + b ^ p := by linarith [Real.rpow_nonneg hb p]

theorem rpow_pred_le {a p : ℝ} (ha : 0 ≤ a) (hp : 1 < p) : a ^ (p - 1) ≤ 1 + a ^ p := by
  simpa using rpow_pred_mul_le zero_le_one ha hp

/-- The stress of the model energies is the singular term `-s (det A)^(-s-1) cof A` up to a
matrix bounded in norm by 135p times one plus the sum of the positive powers. -/
theorem model_stress_split (withCof : Bool) {p s : ℝ} (hp : 3 < p) (A : Mat 3)
    (hd : 0 < A.det) :
    ‖stress (modelEnergy withCof p s) A + (s * A.det ^ (-s - 1)) • cof A‖ ≤
      135 * p * (1 + ‖A‖ ^ p + if withCof then ‖cof A‖ ^ p else 0) := by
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
    change 0 < B.det at hB
    have hc : 0 ≤ (if withCof then ‖cof B‖ ^ p else 0) := by split_ifs <;> positivity
    rw [modelEnergy, ite_eq_left hB, ENNReal.toReal_ofReal (by positivity)]
  have hderiv := (total.congr_of_eventuallyEq heq).fderiv
  have hentry (i j : Fin 3) :
      (stress (modelEnergy withCof p s) A + (s * A.det ^ (-s - 1)) • cof A) i j =
        L1 (Matrix.single i j 1) + (if withCof then L2 (Matrix.single i j 1) else 0) := by
    have hs : stress (modelEnergy withCof p s) A i j =
        L1 (Matrix.single i j 1) + (if withCof then L2 else 0) (Matrix.single i j 1) +
          (-s * A.det ^ (-s - 1)) * D (Matrix.single i j 1) := by
      rw [stress, Matrix.of_apply]
      exact congrArg (fun K : Mat 3 →L[ℝ] ℝ => K (Matrix.single i j 1)) hderiv
    rw [Matrix.add_apply, hs, bD, Matrix.smul_apply, smul_eq_mul]
    cases withCof <;> simp
  have e1 (i j : Fin 3) : |L1 (Matrix.single i j 1)| ≤ 9 * p * (1 + ‖A‖ ^ p) := by
    refine (b1 _ 1 fun k l => abs_single_le i j k l).trans ?_
    rw [mul_one]
    have := rpow_pred_le (norm_nonneg A) (by linarith : 1 < p)
    gcongr
  have e2 (i j : Fin 3) :
      |L2 (Matrix.single i j 1)| ≤ 36 * p * (‖A‖ ^ p + ‖cof A‖ ^ p) := by
    refine (b2 _ (4 * ‖A‖) fun k l => cofEntryDeriv_le A i j k l).trans ?_
    have := rpow_pred_mul_le (norm_nonneg A) (norm_nonneg (cof A)) (by linarith : 1 < p)
    calc 9 * p * (‖cof A‖ ^ (p - 1) * (4 * ‖A‖)) = 36 * p * (‖cof A‖ ^ (p - 1) * ‖A‖) := by ring
      _ ≤ _ := by gcongr
  have hp0 : 0 < p := by linarith
  have ha : 0 ≤ ‖A‖ ^ p := by positivity
  have hc : 0 ≤ ‖cof A‖ ^ p := by positivity
  have hpa : 0 ≤ p * ‖A‖ ^ p := by positivity
  have hpc : 0 ≤ p * ‖cof A‖ ^ p := by positivity
  have hbound := mat_norm_le
    (stress (modelEnergy withCof p s) A + (s * A.det ^ (-s - 1)) • cof A)
    (K := 45 * p * (1 + ‖A‖ ^ p + if withCof then ‖cof A‖ ^ p else 0))
    (by split_ifs <;> positivity) (fun i j => by
      rw [hentry]
      cases withCof
      · have := e1 i j
        simp only [Bool.false_eq_true, ite_false, add_zero]
        nlinarith
      · have h := (abs_add_le (L1 (Matrix.single i j 1)) (L2 (Matrix.single i j 1))).trans
          (add_le_add (e1 i j) (e2 i j))
        simp only [ite_true]
        nlinarith)
  linarith

/-- Both model energies satisfy (W3). -/
theorem model_W3 (withCof : Bool) (p s : ℝ) (hp : 3 < p) (hs : 0 < s) :
    W3 (modelEnergy withCof p s) s := by
  refine ⟨s, 135 * p, hs, by linarith, fun A hd => ?_⟩
  have hsplit := model_stress_split withCof (s := s) hp A hd
  have hdet : 0 ≤ A.det ^ (-s) := by positivity
  have hc : 0 ≤ (if withCof then ‖cof A‖ ^ p else 0) := by split_ifs <;> positivity
  have hW : (modelEnergy withCof p s A).toReal =
      ‖A‖ ^ p + (if withCof then ‖cof A‖ ^ p else 0) + A.det ^ (-s) := by
    rw [modelEnergy, ite_eq_left hd, ENNReal.toReal_ofReal (by positivity)]
  have hnorm : ‖(s * A.det ^ (-s - 1)) • cof A‖ = s * A.det ^ (-s - 1) * ‖cof A‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri := norm_sub_le
    (stress (modelEnergy withCof p s) A + (s * A.det ^ (-s - 1)) • cof A)
    (stress (modelEnergy withCof p s) A)
  rw [add_sub_cancel_left, hnorm] at htri
  have hmono : 135 * p * (1 + ‖A‖ ^ p + if withCof then ‖cof A‖ ^ p else 0) ≤
      135 * p * (1 + (modelEnergy withCof p s A).toReal) := by
    rw [hW]
    have : 0 ≤ 135 * p := by linarith
    refine mul_le_mul_of_nonneg_left ?_ this
    linarith
  linarith

end Elastic
