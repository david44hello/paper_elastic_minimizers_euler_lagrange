-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def entry (i j : Fin 2) : Mat 2 →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp] theorem entry_apply (i j : Fin 2) (A : Mat 2) : entry i j A = A i j := rfl

theorem frob_sq (A : Mat 2) :
    ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

theorem cof_norm_plane (A : Mat 2) : ‖cof A‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frob_sq, frob_sq]
  simp [cof, Matrix.adjugate_fin_two]
  ring

theorem stress_formula {p s : ℝ} (hp : 2 < p) (A : Mat 2) (hd : 0 < A.det) :
    stress (planeDensity p s) A =
      (p * ‖A‖ ^ (p-2)) • A - (s * A.det ^ (-s-1)) • cof A := by
  have h (i j : Fin 2) : HasFDerivAt (fun B : Mat 2 => B i j) (entry i j) A :=
    (entry i j).hasFDerivAt
  have hnorm := (((h 0 0).pow 2).add ((h 0 1).pow 2)).add
    (((h 1 0).pow 2).add ((h 1 1).pow 2))
  have hdet := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hsquare : (fun B : Mat 2 => B 0 0 ^ 2) + (fun B => B 0 1 ^ 2) +
      ((fun B => B 1 0 ^ 2) + (fun B => B 1 1 ^ 2)) = fun B => ‖B‖ ^ 2 := by
    funext B
    exact (frob_sq B).symm
  have hprod : (fun B : Mat 2 => B 0 0) * (fun B => B 1 1) -
      (fun B => B 0 1) * (fun B => B 1 0) = fun B => B.det := by
    funext B
    exact (Matrix.det_fin_two B).symm
  rw [hsquare] at hnorm
  rw [hprod] at hdet
  have total := (hnorm.rpow_const (p := p/2) (Or.inr (by linarith))).add
    (hdet.rpow_const (p := -s) (Or.inl hd.ne'))
  have heq : (fun B => (planeDensity p s B).toReal) =ᶠ[𝓝 A]
      (fun B : Mat 2 => (‖B‖ ^ 2) ^ (p/2)) + (fun B => B.det ^ (-s)) := by
    have hcont : Continuous (fun B : Mat 2 => B.det) := continuous_id.matrix_det
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hd)] with B hB
    change 0 < B.det at hB
    rw [planeDensity, ite_eq_left hB, ENNReal.toReal_ofReal (by positivity), Pi.add_apply,
        ← Real.rpow_two ‖B‖, ← Real.rpow_mul (norm_nonneg _)]
    rw [show (2:ℝ)*(p/2) = p by ring]
  have hpow : (‖A‖ ^ 2) ^ (p/2-1) = ‖A‖ ^ (p-2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  ext i j
  have hderiv := (total.congr_of_eventuallyEq heq).fderiv
  rw [stress, Matrix.of_apply]
  refine (congrArg (fun K : Mat 2 →L[ℝ] ℝ => K (Matrix.single i j 1)) hderiv).trans ?_
  let X : Mat 2 := Matrix.single i j 1
  change (p / 2 * (‖A‖ ^ 2) ^ (p/2-1)) *
    ((2 • A 0 0 ^ (2-1 : ℕ)) * X 0 0 + (2 • A 0 1 ^ (2-1 : ℕ)) * X 0 1 +
      ((2 • A 1 0 ^ (2-1 : ℕ)) * X 1 0 + (2 • A 1 1 ^ (2-1 : ℕ)) * X 1 1)) +
    (-s * A.det ^ (-s-1)) * (A 0 0 * X 1 1 + A 1 1 * X 0 0 -
      (A 0 1 * X 1 0 + A 1 0 * X 0 1)) = _
  dsimp only [X]
  fin_cases i <;> fin_cases j <;>
    simp [hpow, cof, Matrix.adjugate_fin_two] <;> ring

theorem stress_lower {p s : ℝ} (hp : 2 < p) (hs : 0 < s) (A : Mat 2) (hd : 0 < A.det) :
    s * A.det ^ (-s-1) * ‖A‖ ≤ ‖stress (planeDensity p s) A‖ + p * ‖A‖ ^ (p-1) := by
  have ha : A ≠ 0 := by rintro rfl; simp at hd
  have h := norm_sub_norm_le ((s * A.det ^ (-s-1)) • cof A) ((p * ‖A‖ ^ (p-2)) • A)
  rw [norm_sub_rev, ← stress_formula hp A hd, norm_smul, norm_smul, cof_norm_plane,
      Real.norm_of_nonneg (by positivity : 0 ≤ s * A.det ^ (-s-1)),
      Real.norm_of_nonneg (by positivity : 0 ≤ p * ‖A‖ ^ (p-2)),
      mul_assoc p, ← Real.rpow_add_one (norm_ne_zero_iff.mpr ha),
      show p-2+1=p-1 by ring] at h
  linarith

end Elastic
