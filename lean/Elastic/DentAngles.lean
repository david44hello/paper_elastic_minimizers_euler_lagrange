-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Stereo

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace Elastic
namespace Stereo
open SphereCoords

/-! ### The angular cut of the dent

The angle about the vertical axis is measured from the direction `1`. The core circle minus
that point is parametrized by `t ↦ -exp(it)`, `|t| < π`, with `-1` at `t = 0`. So the
point with parameter `t` has absolute angle `π - |t|`. -/

/-- The horizontal part of a point of space as a complex number. -/
def Z (q : Space 3) : ℂ := (q 0:ℂ) + (q 1:ℂ) * Complex.I

/-- The parametrization of the unit circle that is centred at `-1`. -/
def cutPoint (t : ℝ) : ℂ := -Complex.exp (t * Complex.I)

variable {q : Space 3} {e t : ℝ}

theorem angleAbs_eq (q : Space 3) : angleAbs q = |Complex.arg (Z q)| := rfl

/-- The first component of the inverse projection is a positive multiple of `Z q`. -/
theorem fst_lift3_eq (q : Space 3) :
    (lift3 q).1 = ((2 / (radSq q + 1) : ℝ) : ℂ) * Z q := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp only [lift3, Z, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
    ring
  · rw [Complex.im_ofReal_mul]
    simp only [lift3, Z, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
    ring

theorem dir_fst_lift3 (q : Space 3) : dir (lift3 q).1 = dir (Z q) := by
  rw [fst_lift3_eq, dir_mul (div_pos two_pos (radSq_pos q))]

theorem Z_ne_zero (hq : q ∈ tubeRegion) : Z q ≠ 0 := fun h =>
  fst_lift3_ne_zero hq (by rw [fst_lift3_eq, h, mul_zero])

/-- The direction of a nonzero number is the exponential of its argument. -/
theorem dir_eq_exp {z : ℂ} (hz : z ≠ 0) : dir z = Complex.exp (Complex.arg z * Complex.I) := by
  have hn : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [dir, div_eq_iff hn, mul_comm, Complex.norm_mul_exp_arg_mul_I]

theorem arg_dir {z : ℂ} (hz : z ≠ 0) : Complex.arg (dir z) = Complex.arg z := by
  rw [dir, div_eq_inv_mul, ← Complex.ofReal_inv,
    Complex.arg_ofReal_mul (inv_pos.mpr (norm_pos_iff.mpr hz))]

theorem angleAbs_eq_dir (hq : q ∈ tubeRegion) :
    angleAbs q = |Complex.arg (dir (lift3 q).1)| := by
  rw [dir_fst_lift3, arg_dir (Z_ne_zero hq), angleAbs_eq]

theorem arg_exp_Ioc {s : ℝ} (hs : s ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (Complex.exp (s * Complex.I)) = s := by
  rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hs]

theorem cutPoint_eq_add (t : ℝ) :
    cutPoint t = Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [cutPoint, Complex.ofReal_add, add_mul, Complex.exp_add_pi_mul_I]

theorem cutPoint_eq_sub (t : ℝ) :
    cutPoint t = Complex.exp (((t - Real.pi : ℝ) : ℂ) * Complex.I) := by
  rw [cutPoint, Complex.ofReal_sub, sub_mul, Complex.exp_sub_pi_mul_I]

/-- The point with parameter `t` has absolute angle `π - |t|`. -/
theorem abs_arg_cutPoint (ht : |t| ≤ Real.pi) :
    |Complex.arg (cutPoint t)| = Real.pi - |t| := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  rcases le_or_gt t 0 with h | h
  · rw [cutPoint_eq_add, arg_exp_Ioc ⟨by linarith, by linarith⟩, abs_of_nonpos h,
      abs_of_nonneg (by linarith)]
    ring
  · rw [cutPoint_eq_sub, arg_exp_Ioc ⟨by linarith, by linarith⟩, abs_of_pos h,
      abs_of_nonpos (by linarith)]
    ring

/-- Every direction is a point of the parametrization, with `|t| = π - |arg|`. -/
theorem exists_cutPoint {z : ℂ} (hz : z ≠ 0) :
    ∃ t : ℝ, |t| = Real.pi - |Complex.arg z| ∧ cutPoint t = dir z := by
  have h1 := Complex.neg_pi_lt_arg z
  have h2 := Complex.arg_le_pi z
  rcases le_or_gt (Complex.arg z) 0 with h | h
  · refine ⟨Complex.arg z + Real.pi, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos h]
      ring
    · rw [cutPoint_eq_sub, add_sub_cancel_right, dir_eq_exp hz]
  · refine ⟨Complex.arg z - Real.pi, ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith), abs_of_pos h]
      ring
    · rw [cutPoint_eq_add, sub_add_cancel, dir_eq_exp hz]

/-- If `q` lies over the point with parameter `t`, then its absolute angle is `π - |t|`. -/
theorem angleAbs_of_cutPoint (hq : q ∈ tubeRegion) (ht : |t| ≤ Real.pi)
    (h : cutPoint t = dir (lift3 q).1) : angleAbs q = Real.pi - |t| := by
  rw [angleAbs_eq_dir hq, ← h, abs_arg_cutPoint ht]

theorem exists_cutPoint_tube (hq : q ∈ tubeRegion) :
    ∃ t : ℝ, |t| = Real.pi - angleAbs q ∧ cutPoint t = dir (lift3 q).1 := by
  obtain ⟨t, h1, h2⟩ := exists_cutPoint (Z_ne_zero hq)
  exact ⟨t, by rw [h1, angleAbs_eq], by rw [h2, dir_fst_lift3]⟩

/-- The closed arc `|t| ≤ π - e` is the part of the tube with absolute angle at least `e`. -/
theorem closed_cut (hq : q ∈ tubeRegion) (he : e ∈ Ioo (0:ℝ) 1) :
    (∃ t : ℝ, |t| ≤ Real.pi - e ∧ -Complex.exp (t * Complex.I) = dir (lift3 q).1) ↔
      e ≤ angleAbs q := by
  constructor
  · rintro ⟨t, ht, h⟩
    rw [angleAbs_of_cutPoint hq (by linarith [he.1]) h]
    linarith
  · intro h
    obtain ⟨t, h1, h2⟩ := exists_cutPoint_tube hq
    exact ⟨t, by linarith, h2⟩

/-- The open arc `|t| < π - e` is the part of the tube with absolute angle larger than `e`. -/
theorem open_cut (hq : q ∈ tubeRegion) (he : e ∈ Ioo (0:ℝ) 1) :
    (∃ t : ℝ, |t| < Real.pi - e ∧ -Complex.exp (t * Complex.I) = dir (lift3 q).1) ↔
      e < angleAbs q := by
  constructor
  · rintro ⟨t, ht, h⟩
    rw [angleAbs_of_cutPoint hq (by linarith [he.1]) h]
    linarith
  · intro h
    obtain ⟨t, h1, h2⟩ := exists_cutPoint_tube hq
    exact ⟨t, by linarith, h2⟩

/-- The parametrization is injective on `|t| < π`. -/
theorem injOn_cut :
    InjOn (fun t : ℝ => -Complex.exp (t * Complex.I)) {t : ℝ | |t| < Real.pi} := by
  intro s hs t ht h
  obtain ⟨hs1, hs2⟩ := abs_lt.mp (show |s| < Real.pi from hs)
  obtain ⟨ht1, ht2⟩ := abs_lt.mp (show |t| < Real.pi from ht)
  have h' : Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) := neg_injective h
  rw [← arg_exp_Ioc ⟨hs1, hs2.le⟩, h', arg_exp_Ioc ⟨ht1, ht2.le⟩]

end Stereo
end Elastic
