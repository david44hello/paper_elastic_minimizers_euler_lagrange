-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.ModelStress
public import Elastic.ChartEnergy

@[expose] public section

noncomputable section
open scoped Matrix.Norms.Frobenius
namespace Elastic

theorem frob_trace (A : Mat 3) : ‖A‖ ^ 2 = (A * A.transpose).trace := by
  rw [mat_norm_sq]
  simp [Matrix.trace,Matrix.mul_apply,pow_two]

theorem rotate_right (A R : Mat 3) (hr : R.transpose * R = 1) : ‖A*R‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),frob_trace,frob_trace,Matrix.transpose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc A R, mul_eq_one_comm.mp hr,Matrix.mul_one]

theorem rotate_both (A L R : Mat 3) (hl : L.transpose * L = 1) (hr : R.transpose * R = 1) :
    ‖L*A*R‖ = ‖A‖ := by
  rw [rotate_right _ _ hr,← Matrix.frobenius_norm_transpose, Matrix.transpose_mul,
    rotate_right _ _ (by rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp hl),
    Matrix.frobenius_norm_transpose]

theorem rotation_cof (L : Mat 3) (hl : L.transpose * L = 1) (hd : L.det = 1) : cof L = L := by
  have h : L.adjugate = L.transpose := by
    calc
      L.adjugate = (L.transpose * L)*L.adjugate := by rw [hl, Matrix.one_mul]
      _ = L.transpose := by rw [Matrix.mul_assoc,Matrix.mul_adjugate,hd,one_smul,Matrix.mul_one]
  rw [cof,h,Matrix.transpose_transpose]

theorem model_invariance (withCof : Bool) (p s : ℝ) (A L R : Mat 3)
    (hL : L.transpose * L = 1) (hLd : L.det = 1) (hR : R.transpose * R = 1) (hRd : R.det = 1) :
    modelEnergy withCof p s (L * A * R) = modelEnergy withCof p s A := by
  unfold modelEnergy
  rw [Matrix.det_mul,Matrix.det_mul,hLd,hRd,one_mul,mul_one,rotate_both A L R hL hR,
    chart_cof_mul,chart_cof_mul,rotation_cof L hL hLd,rotation_cof R hR hRd,
    rotate_both _ L R hL hR]

end Elastic
