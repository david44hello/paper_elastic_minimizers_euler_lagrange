-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Models
public import Elastic.ChartEnergy

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### The model energies in real form -/

/-- The common real formula, in the independent variables `(X, Y, d)`. -/
def modelReal (withCof : Bool) (p s : ℝ) (X Y : Mat 3) (d : ℝ) : ℝ :=
  ‖X‖ ^ p + (if withCof then ‖Y‖ ^ p else 0) + d ^ (-s)

theorem modelEnergy_of_pos (withCof : Bool) (p s : ℝ) {A : Mat 3} (hA : 0 < A.det) :
    modelEnergy withCof p s A = ENNReal.ofReal (modelReal withCof p s A (cof A) A.det) := by
  rw [modelEnergy, ite_eq_left hA, modelReal]

theorem modelEnergy_of_nonpos (withCof : Bool) (p s : ℝ) {A : Mat 3} (hA : A.det ≤ 0) :
    modelEnergy withCof p s A = ⊤ := by
  rw [modelEnergy, ite_eq_right (not_lt.2 hA)]

theorem cofTerm_nonneg (withCof : Bool) (p : ℝ) (Y : Mat 3) :
    0 ≤ (if withCof then ‖Y‖ ^ p else 0 : ℝ) := by
  split_ifs
  · positivity
  · exact le_rfl

theorem modelReal_nonneg (withCof : Bool) (p s : ℝ) (X Y : Mat 3) {d : ℝ} (hd : 0 < d) :
    0 ≤ modelReal withCof p s X Y d := by
  have middle := cofTerm_nonneg withCof p Y
  unfold modelReal
  positivity

theorem toReal_modelEnergy (withCof : Bool) (p s : ℝ) {A : Mat 3} (hA : 0 < A.det) :
    (modelEnergy withCof p s A).toReal = modelReal withCof p s A (cof A) A.det := by
  rw [modelEnergy_of_pos withCof p s hA,
    ENNReal.toReal_ofReal (modelReal_nonneg withCof p s A (cof A) hA)]

/-! ### Convexity in the independent variables -/

theorem norm_rpow_convex {p : ℝ} (hp : 1 ≤ p) (X Y : Mat 3) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : ‖a • X + b • Y‖ ^ p ≤ a * ‖X‖ ^ p + b * ‖Y‖ ^ p := by
  have triangle : ‖a • X + b • Y‖ ≤ a * ‖X‖ + b * ‖Y‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have scalar := (convexOn_rpow hp).2 (mem_Ici.2 (norm_nonneg X)) (mem_Ici.2 (norm_nonneg Y))
    ha hb hab
  simp only [smul_eq_mul] at scalar
  exact (Real.rpow_le_rpow (norm_nonneg _) triangle (by linarith)).trans scalar

theorem rpow_neg_convex {s : ℝ} (hs : 0 ≤ s) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ (-s) ≤ a * x ^ (-s) + b * y ^ (-s) := by
  have mid : 0 < a * x + b * y := by
    have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hx) (mem_Ioi.2 hy) ha hb hab
    simpa only [smul_eq_mul, mem_Ioi] using this
  have logs := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 hx) (mem_Ioi.2 hy) ha hb hab
  have exps := convexOn_exp.2 (mem_univ (Real.log x * -s)) (mem_univ (Real.log y * -s)) ha hb hab
  simp only [smul_eq_mul] at logs exps
  rw [Real.rpow_def_of_pos mid, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  refine (Real.exp_le_exp.2 ?_).trans exps
  nlinarith [mul_le_mul_of_nonneg_right logs hs]

theorem modelReal_convex (withCof : Bool) {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s)
    (X₁ X₂ Y₁ Y₂ : Mat 3) {d₁ d₂ : ℝ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    modelReal withCof p s (a • X₁ + b • X₂) (a • Y₁ + b • Y₂) (a * d₁ + b * d₂) ≤
      a * modelReal withCof p s X₁ Y₁ d₁ + b * modelReal withCof p s X₂ Y₂ d₂ := by
  have first := norm_rpow_convex hp X₁ X₂ ha hb hab
  have second := norm_rpow_convex hp Y₁ Y₂ ha hb hab
  have third := rpow_neg_convex hs h₁ h₂ ha hb hab
  unfold modelReal
  cases withCof
  · simp only [Bool.false_eq_true, ite_false]
    linarith
  · simp only [ite_true]
    linarith

/-- The extended convex function of `(A, cof A, det A)` that represents the energy. -/
def modelLift (withCof : Bool) (p s : ℝ) (z : Mat 3 × Mat 3 × ℝ) : ℝ≥0∞ :=
  if 0 < z.2.2 then ENNReal.ofReal (modelReal withCof p s z.1 z.2.1 z.2.2) else ⊤

theorem modelLift_le_iff (withCof : Bool) (p s : ℝ) (z : Mat 3 × Mat 3 × ℝ) {t : ℝ}
    (ht : 0 ≤ t) : modelLift withCof p s z ≤ ENNReal.ofReal t ↔
      0 < z.2.2 ∧ modelReal withCof p s z.1 z.2.1 z.2.2 ≤ t := by
  unfold modelLift
  split_ifs with hz
  · rw [ENNReal.ofReal_le_ofReal_iff ht]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  · refine ⟨fun h => ?_, fun h => absurd h.1 hz⟩
    exact absurd (top_le_iff.1 h) ENNReal.ofReal_ne_top

theorem polyconvex_modelEnergy (withCof : Bool) {p s : ℝ} (hp : 1 ≤ p) (hs : 0 ≤ s) :
    polyconvex (modelEnergy withCof p s) := by
  refine ⟨modelLift withCof p s, ?_, fun A => rfl⟩
  rintro ⟨⟨X₁, Y₁, d₁⟩, t₁⟩ ⟨ht₁, hz₁⟩ ⟨⟨X₂, Y₂, d₂⟩, t₂⟩ ⟨ht₂, hz₂⟩ a b ha hb hab
  simp only at ht₁ ht₂ hz₁ hz₂
  rw [modelLift_le_iff withCof p s _ ht₁] at hz₁
  rw [modelLift_le_iff withCof p s _ ht₂] at hz₂
  obtain ⟨hd₁, he₁⟩ := hz₁
  obtain ⟨hd₂, he₂⟩ := hz₂
  simp only at hd₁ hd₂ he₁ he₂
  have height : 0 ≤ a * t₁ + b * t₂ := by positivity
  have mid : 0 < a * d₁ + b * d₂ := by
    have := (convex_Ioi (0 : ℝ)) (mem_Ioi.2 hd₁) (mem_Ioi.2 hd₂) ha hb hab
    simpa only [smul_eq_mul, mem_Ioi] using this
  refine ⟨height, ?_⟩
  refine (modelLift_le_iff withCof p s _ height).2 ⟨mid, ?_⟩
  refine (modelReal_convex withCof hp hs X₁ X₂ Y₁ Y₂ hd₁ hd₂ ha hb hab).trans ?_
  gcongr

/-! ### Regularity on the matrices with positive determinant -/

theorem contDiff_entry (i j : Fin 3) : ContDiff ℝ 1 (fun A : Mat 3 => A i j) :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff

theorem contDiff_det : ContDiff ℝ 1 (fun A : Mat 3 => A.det) := by
  simp only [Matrix.det_fin_three]
  repeat' first
    | exact contDiff_entry _ _
    | apply ContDiff.add
    | apply ContDiff.neg
    | apply ContDiff.mul

theorem contDiff_cof_entry (i j : Fin 3) : ContDiff ℝ 1 (fun A : Mat 3 => cof A i j) := by
  simp only [cof, Matrix.adjugate_fin_three, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp <;>
    repeat' first
      | exact contDiff_entry _ _
      | apply ContDiff.add
      | apply ContDiff.neg
      | apply ContDiff.mul

theorem norm_rpow_eq_sum (p : ℝ) (A : Mat 3) :
    ‖A‖ ^ p = (∑ i, ∑ j, A i j ^ 2) ^ (p / 2) := by
  rw [frobenius_norm_eq_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- For `p ≥ 2` the function `|F|^p` is of class `C¹` if the entries of `F` are. -/
theorem contDiff_norm_rpow {p : ℝ} (hp : 2 ≤ p) {F : Mat 3 → Mat 3}
    (hF : ∀ i j, ContDiff ℝ 1 (fun A => F A i j)) : ContDiff ℝ 1 (fun A => ‖F A‖ ^ p) := by
  simp only [norm_rpow_eq_sum]
  have squares : ContDiff ℝ 1 (fun A => ∑ i, ∑ j, F A i j ^ 2) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hF i j).pow 2
  have outer : ContDiff ℝ 1 (fun x : ℝ => x ^ (p / 2)) := by
    have := Real.contDiff_rpow_const_of_le (p := p / 2) (n := 1) (by push_cast; linarith)
    exact_mod_cast this
  exact outer.comp squares

theorem contDiffOn_modelEnergy (withCof : Bool) {p : ℝ} (s : ℝ) (hp : 2 ≤ p) :
    ContDiffOn ℝ 1 (fun A => (modelEnergy withCof p s A).toReal) {A | 0 < A.det} := by
  have formula : ContDiffOn ℝ 1 (fun A : Mat 3 => modelReal withCof p s A (cof A) A.det)
      {A | 0 < A.det} := by
    unfold modelReal
    refine ContDiffOn.add (ContDiff.contDiffOn ?_) ?_
    · refine (contDiff_norm_rpow hp contDiff_entry).add ?_
      cases withCof
      · simpa only [Bool.false_eq_true, ite_false] using contDiff_const
      · simpa only [ite_true] using contDiff_norm_rpow hp contDiff_cof_entry
    · exact contDiff_det.contDiffOn.rpow_const_of_ne fun A hA => ne_of_gt hA
  exact formula.congr fun A hA => toReal_modelEnergy withCof p s hA

/-! ### Blow-up as the determinant tends to zero -/

theorem modelEnergy_blowup (withCof : Bool) (p : ℝ) {s : ℝ} (hs : 0 < s) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Mat 3, 0 < A.det → A.det < ε →
      ENNReal.ofReal M ≤ modelEnergy withCof p s A := by
  have height : 0 < max M 1 := lt_max_of_lt_right one_pos
  refine ⟨max M 1 ^ (-s⁻¹), by positivity, fun A hA small => ?_⟩
  rw [modelEnergy_of_pos withCof p s hA]
  refine ENNReal.ofReal_le_ofReal ?_
  have inverse : (max M 1 ^ (-s⁻¹)) ^ (-s) = max M 1 := by
    rw [← Real.rpow_mul height.le, neg_mul_neg, inv_mul_cancel₀ hs.ne', Real.rpow_one]
  have singular : max M 1 ≤ A.det ^ (-s) := by
    calc
      max M 1 = (max M 1 ^ (-s⁻¹)) ^ (-s) := inverse.symm
      _ ≤ A.det ^ (-s) := Real.rpow_le_rpow_of_nonpos hA small.le (by linarith)
  have first : 0 ≤ ‖A‖ ^ p := by positivity
  have middle := cofTerm_nonneg withCof p (cof A)
  have bound : M ≤ max M 1 := le_max_left _ _
  unfold modelReal
  linarith

/-! ### The two hypotheses -/

theorem W1_modelEnergy (withCof : Bool) {p s : ℝ} (hp : 2 ≤ p) (hs : 0 < s) :
    W1 (modelEnergy withCof p s) := by
  refine ⟨polyconvex_modelEnergy withCof (by linarith) hs.le, fun A hA => ?_,
    contDiffOn_modelEnergy withCof s hp, fun A hA => modelEnergy_of_nonpos withCof p s hA,
    modelEnergy_blowup withCof p hs⟩
  rw [modelEnergy_of_pos withCof p s hA]
  exact ENNReal.ofReal_lt_top

/-- Since `|cof A| ≤ |A|²`, the power `|cof A|^(p/2)` is controlled by `|A|^p`. -/
theorem norm_cof_rpow_half_le {p : ℝ} (hp : 0 ≤ p) (A : Mat 3) :
    ‖cof A‖ ^ (p / 2) ≤ ‖A‖ ^ p := by
  calc
    ‖cof A‖ ^ (p / 2) ≤ (‖A‖ ^ 2) ^ (p / 2) :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_cof_le_sq A) (by linarith)
    _ = ‖A‖ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg A)]
      congr 1
      push_cast
      ring

theorem W2_modelEnergy (withCof : Bool) {p : ℝ} (s : ℝ) (hp : 0 ≤ p) :
    W2 (modelEnergy withCof p s) p (if withCof then p else p / 2) s := by
  refine ⟨1 / 2, 1, by norm_num, one_pos, fun A hA => ?_⟩
  rw [toReal_modelEnergy withCof p s hA]
  have first : 0 ≤ ‖A‖ ^ p := by positivity
  have second : 0 ≤ ‖cof A‖ ^ p := by positivity
  have third : 0 ≤ A.det ^ (-s) := by positivity
  have half := norm_cof_rpow_half_le hp A
  unfold modelReal
  cases withCof
  · simp only [Bool.false_eq_true, ite_false]
    constructor <;> linarith
  · simp only [ite_true]
    constructor <;> linarith

/-- Both model energies satisfy (W1) and (W2), with `q = p` and `q = p / 2`, respectively. -/
theorem modelEnergy_W1_W2 : ∀ (withCof : Bool) (p s : ℝ), 3 < p → 0 < s →
    W1 (modelEnergy withCof p s) ∧
      W2 (modelEnergy withCof p s) p (if withCof then p else p / 2) s :=
  fun withCof _ s hp hs =>
    ⟨W1_modelEnergy withCof (by linarith) hs, W2_modelEnergy withCof s (by linarith)⟩

end Elastic
