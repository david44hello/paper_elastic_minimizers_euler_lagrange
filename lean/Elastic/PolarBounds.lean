-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- PolarBounds.lean - quantitative regularity of the polar parametrization in Proposition 4.1, Step 2.
-- version 0.10 - Two-sided Lipschitz bounds, the derivative lower bound, smooth inverses.
public import Elastic.InsideOut

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff

namespace Elastic
namespace InsideOut

open Complex (I)

/-! ### Chords -/

/-- The chord between two points of the unit circle. -/
theorem norm_exp_sub_exp (θ θ' : ℝ) :
    ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖ = 2 * |Real.sin ((θ - θ') / 2)| := by
  have h1 : Complex.exp (θ * I) - Complex.exp (θ' * I) =
      Complex.exp (θ' * I) * (Complex.exp (I * (θ - θ' : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]

/-- A chord is not longer than its arc. -/
theorem norm_exp_sub_exp_le (θ θ' : ℝ) :
    ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖ ≤ |θ - θ'| := by
  rw [norm_exp_sub_exp]
  have h := Real.abs_sin_le_abs (x := (θ - θ') / 2)
  rw [abs_div, abs_two] at h
  linarith

/-- An arc of length at most `π` is at most `π/2` times its chord. -/
theorem le_norm_exp_sub_exp {θ θ' : ℝ} (hle : |θ - θ'| ≤ Real.pi) :
    |θ - θ'| ≤ Real.pi / 2 * ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖ := by
  have hpi := Real.pi_pos
  have h := Real.mul_abs_le_abs_sin (x := (θ - θ') / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h
  rw [norm_exp_sub_exp]
  calc
    |θ - θ'| = Real.pi / 2 * (2 * (2 / Real.pi * (|θ - θ'| / 2))) := by field_simp
    _ ≤ _ := by gcongr

/-- The law of cosines: `|s e^{iθ} - t e^{iθ'}|² = (s-t)² + s t |e^{iθ} - e^{iθ'}|²`. -/
theorem norm_polar_sub_sq (s t θ θ' : ℝ) :
    ‖(s : ℂ) * Complex.exp (θ * I) - t * Complex.exp (θ' * I)‖ ^ 2 =
      (s - t) ^ 2 + s * t * ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (s ^ 2 - s * t) * Real.sin_sq_add_cos_sq θ +
    (t ^ 2 - s * t) * Real.sin_sq_add_cos_sq θ'

/-- The difference of the radii is at most the distance of the points. -/
theorem abs_sub_le_norm_polar_sub {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (θ θ' : ℝ) :
    |s - t| ≤ ‖(s : ℂ) * Complex.exp (θ * I) - t * Complex.exp (θ' * I)‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_polar_sub_sq]
  exact le_add_of_nonneg_right (by positivity)

/-- Outside the disc of radius `a` the chord contributes at least with the factor `a`. -/
theorem mul_chord_le_norm_polar_sub {a s t : ℝ} (ha : 0 ≤ a) (hs : a ≤ s) (ht : a ≤ t)
    (θ θ' : ℝ) : a * ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖ ≤
      ‖(s : ℂ) * Complex.exp (θ * I) - t * Complex.exp (θ' * I)‖ := by
  refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [norm_polar_sub_sq, mul_pow]
  have h1 : a ^ 2 ≤ s * t := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1
    (sq_nonneg ‖Complex.exp (θ * I) - Complex.exp (θ' * I)‖)
  linarith [sq_nonneg (s - t)]

namespace IsProfile

variable {rH : ℝ → ℝ} {r : ℝ → ℝ → ℝ} {m : ℝ} {K : ℝ≥0}

/-! ### Two-sided Lipschitz bounds -/

/-- The radial function is bounded by `m + K`. -/
theorem le_add_lipschitz (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (θ : ℝ) : r ρ θ ≤ m + K := by
  have h1 := hL.dist_le_mul (ρ, θ) hρ.1 (1, θ) (show (0 : ℝ) ≤ 1 from zero_le_one)
  have h2 : dist ((ρ, θ) : ℝ × ℝ) (1, θ) ≤ 1 := by
    rw [Prod.dist_eq]
    refine max_le ?_ (by simp)
    change dist ρ 1 ≤ 1
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  change dist (r ρ θ) (r 1 θ) ≤ _ at h1
  rw [h.of_half_le 1 (by norm_num), Real.dist_eq] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
  linarith [le_abs_self (r ρ θ - m)]

theorem radius_le (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (θ : ℝ) : radius r ρ θ ≤ m + K := by
  have h1 := h.le_add_lipschitz hL hρ θ
  have h2 : 0 ≤ r ρ θ := h.pos.le.trans (h.le ρ θ)
  unfold radius
  nlinarith [hρ.1, hρ.2]

theorem le_radius (h : IsProfile r rH m) {ρ R : ℝ} (hρ : ρ ≤ R) (hR : R < 1) (θ : ℝ) :
    (1 - R) * m ≤ radius r ρ θ :=
  mul_le_mul (by linarith) (h.le ρ θ) h.pos.le (by linarith)

/-- The distance from the origin is Lipschitz in both variables. -/
theorem abs_radius_sub_le (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    {x y : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) (hy : y.1 ∈ Icc (0 : ℝ) 1) :
    |radius r x.1 x.2 - radius r y.1 y.2| ≤ (m + 2 * K) * dist x y := by
  have h1 := hL.dist_le_mul x hx.1 y hy.1
  rw [Real.dist_eq] at h1
  have h2 : |y.1 - x.1| ≤ dist x y := by
    rw [abs_sub_comm]
    exact le_max_left _ _
  have h3 : |1 - x.1| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h4 : |r y.1 y.2| ≤ m + K := by
    rw [abs_of_nonneg (h.pos.le.trans (h.le _ _))]
    exact h.le_add_lipschitz hL hy y.2
  calc
    _ = |(1 - x.1) * (r x.1 x.2 - r y.1 y.2) + (y.1 - x.1) * r y.1 y.2| := by
      unfold radius
      congr 1
      ring
    _ ≤ |1 - x.1| * |r x.1 x.2 - r y.1 y.2| + |y.1 - x.1| * |r y.1 y.2| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    _ ≤ 1 * (K * dist x y) + dist x y * (m + K) := by gcongr
    _ = _ := by ring

/-- For a fixed `ρ` the distance from the origin has the Lipschitz constant `K` in the angle. -/
theorem abs_radius_angle_sub_le (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (θ θ' : ℝ) :
    |radius r ρ θ - radius r ρ θ'| ≤ K * |θ - θ'| := by
  have h1 := hL.dist_le_mul (ρ, θ) hρ.1 (ρ, θ') hρ.1
  change dist (r ρ θ) (r ρ θ') ≤ _ at h1
  have h2 : dist ((ρ, θ) : ℝ × ℝ) (ρ, θ') = |θ - θ'| := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
  rw [h2, Real.dist_eq] at h1
  unfold radius
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hρ.2)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans h1
  linarith [hρ.1]

/-- The radial lower bound without an order of the two points. -/
theorem mul_abs_sub_le (h : IsProfile r rH m) (θ : ℝ) {ρ ρ' : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hρ' : ρ' ∈ Icc (0 : ℝ) 1) : m / 2 * |ρ - ρ'| ≤ |radius r ρ θ - radius r ρ' θ| := by
  rcases le_total ρ ρ' with hle | hle
  · have h1 := h.radius_sub_le θ hρ.1 hle hρ'.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    linarith [le_abs_self (radius r ρ θ - radius r ρ' θ)]
  · have h1 := h.radius_sub_le θ hρ'.1 hle hρ.2
    rw [abs_of_nonneg (sub_nonneg.2 hle)]
    linarith [neg_abs_le (radius r ρ θ - radius r ρ' θ)]

/-- The map `g` is Lipschitz on the whole strip `0 ≤ ρ ≤ 1`. -/
theorem dist_polarMap_le (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    {x y : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) (hy : y.1 ∈ Icc (0 : ℝ) 1) :
    dist (polarMap r x) (polarMap r y) ≤ (2 * m + 3 * K) * dist x y := by
  have h1 := h.abs_radius_sub_le hL hx hy
  have h2 : |x.2 - y.2| ≤ dist x y := le_max_right _ _
  have h3 : |radius r y.1 y.2| ≤ m + K := by
    have h0 : 0 ≤ radius r y.1 y.2 :=
      mul_nonneg (sub_nonneg.2 hy.2) (h.pos.le.trans (h.le _ _))
    rw [abs_of_nonneg h0]
    exact h.radius_le hL hy y.2
  have h4 : polarMap r x - polarMap r y =
      ((radius r x.1 x.2 - radius r y.1 y.2 : ℝ) : ℂ) * Complex.exp (x.2 * I) +
        (radius r y.1 y.2 : ℂ) * (Complex.exp (x.2 * I) - Complex.exp (y.2 * I)) := by
    unfold polarMap
    push_cast
    ring
  rw [dist_eq_norm, h4]
  calc
    _ ≤ |radius r x.1 x.2 - radius r y.1 y.2| +
        |radius r y.1 y.2| * ‖Complex.exp (x.2 * I) - Complex.exp (y.2 * I)‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ (m + 2 * K) * dist x y + (m + K) * dist x y := by
      have h5 := (norm_exp_sub_exp_le x.2 y.2).trans h2
      have h6 : 0 ≤ m + K := (abs_nonneg _).trans h3
      gcongr
    _ = _ := by ring

/-- The constant in the lower bound, for `ρ ≤ R`. -/
def lowerConst (m : ℝ) (K : ℝ≥0) (R : ℝ) : ℝ :=
  2 / m * (1 + K * (Real.pi / (2 * ((1 - R) * m)))) + Real.pi / (2 * ((1 - R) * m))

theorem lowerConst_pos (h : IsProfile r rH m) {R : ℝ} (hR : R < 1) : 0 < lowerConst m K R := by
  have h1 := h.pos
  have h2 : 0 < 1 - R := sub_pos.2 hR
  have h3 := Real.pi_pos
  unfold lowerConst
  positivity

/-- The inverse estimate for all pairs with `0 ≤ ρ, ρ' ≤ R < 1` and `|θ - θ'| ≤ π`. -/
theorem dist_le_polarMap (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) {R : ℝ} (hR : R < 1)
    {x y : ℝ × ℝ} (hx : x.1 ∈ Icc 0 R) (hy : y.1 ∈ Icc 0 R) (hxy : |x.2 - y.2| ≤ Real.pi) :
    dist x y ≤ lowerConst m K R * dist (polarMap r x) (polarMap r y) := by
  have hm := h.pos
  have hpi := Real.pi_pos
  have ha : 0 < (1 - R) * m := mul_pos (sub_pos.2 hR) hm
  have hx1 : x.1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hR.le⟩
  have hy1 : y.1 ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hR.le⟩
  have hRx := h.le_radius hx.2 hR x.2
  have hRy := h.le_radius hy.2 hR y.2
  set D := dist (polarMap r x) (polarMap r y) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have h1 : |radius r x.1 x.2 - radius r y.1 y.2| ≤ D := by
    rw [hD, dist_eq_norm]
    exact abs_sub_le_norm_polar_sub (ha.le.trans hRx) (ha.le.trans hRy) x.2 y.2
  have h2 : (1 - R) * m * ‖Complex.exp (x.2 * I) - Complex.exp (y.2 * I)‖ ≤ D := by
    rw [hD, dist_eq_norm]
    exact mul_chord_le_norm_polar_sub ha.le hRx hRy x.2 y.2
  have h3 : |x.2 - y.2| ≤ Real.pi / (2 * ((1 - R) * m)) * D := by
    refine (le_norm_exp_sub_exp hxy).trans ?_
    calc
      _ = Real.pi / (2 * ((1 - R) * m)) *
          ((1 - R) * m * ‖Complex.exp (x.2 * I) - Complex.exp (y.2 * I)‖) := by
        have := ha.ne'
        have h1R : 1 - R ≠ 0 := (sub_pos.2 hR).ne'
        field_simp
      _ ≤ _ := by gcongr
  have h4 : m / 2 * |x.1 - y.1| ≤ D + K * |x.2 - y.2| := by
    refine (h.mul_abs_sub_le y.2 hx1 hy1).trans ?_
    have h5 := abs_radius_angle_sub_le hL hx1 y.2 x.2
    rw [abs_sub_comm y.2 x.2] at h5
    have h6 := abs_add_le (radius r x.1 y.2 - radius r x.1 x.2)
      (radius r x.1 x.2 - radius r y.1 y.2)
    rw [sub_add_sub_cancel] at h6
    linarith
  have h7 : |x.1 - y.1| ≤ 2 / m * (1 + K * (Real.pi / (2 * ((1 - R) * m)))) * D := by
    calc
      |x.1 - y.1| = 2 / m * (m / 2 * |x.1 - y.1|) := by field_simp
      _ ≤ 2 / m * (D + K * (Real.pi / (2 * ((1 - R) * m)) * D)) := by
        have h8 := mul_le_mul_of_nonneg_left h3 K.coe_nonneg
        have h9 := h4.trans (add_le_add_right h8 D)
        gcongr
      _ = _ := by ring
  have h10 : 0 < 1 - R := sub_pos.2 hR
  have h11 : 0 ≤ 2 / m * (1 + K * (Real.pi / (2 * ((1 - R) * m)))) * D := by positivity
  have h12 : 0 ≤ Real.pi / (2 * ((1 - R) * m)) * D := by positivity
  unfold lowerConst
  rw [add_mul]
  refine max_le ?_ ?_
  · rw [Real.dist_eq]
    linarith
  · rw [Real.dist_eq]
    linarith

/-- The constants of the two-sided bound do not depend on the centre `θ₀` of the sector. -/
theorem exists_bilipschitz_uniform (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) {R : ℝ} (hR : R < 1) :
    ∃ L L' : ℝ, 0 ≤ L ∧ 0 < L' ∧ ∀ θ₀ : ℝ,
      ∀ x ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ R ∧ |x.2 - θ₀| ≤ Real.pi / 3},
      ∀ y ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ R ∧ |x.2 - θ₀| ≤ Real.pi / 3},
        dist (polarMap r x) (polarMap r y) ≤ L * dist x y ∧
        dist x y ≤ L' * dist (polarMap r x) (polarMap r y) := by
  have hm := h.pos
  refine ⟨2 * m + 3 * K, lowerConst m K R, by positivity, h.lowerConst_pos hR, ?_⟩
  rintro θ₀ x ⟨hx0, hxR, hxθ⟩ y ⟨hy0, hyR, hyθ⟩
  refine ⟨h.dist_polarMap_le hL ⟨hx0, hxR.trans hR.le⟩ ⟨hy0, hyR.trans hR.le⟩,
    h.dist_le_polarMap hL hR ⟨hx0, hxR⟩ ⟨hy0, hyR⟩ ?_⟩
  have h1 := abs_sub_le x.2 θ₀ y.2
  rw [abs_sub_comm θ₀ y.2] at h1
  linarith [Real.pi_pos]

/-- Proposition 4.1, Step 2: the map `g` is bi-Lipschitz on each rectangle `0 ≤ ρ ≤ R < 1`,
`|θ - θ₀| ≤ π/3`. The rectangle contains the face `ρ = 0`. -/
theorem exists_bilipschitz (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) {R : ℝ} (hR : R < 1)
    (θ₀ : ℝ) :
    ∃ L L' : ℝ, 0 ≤ L ∧ 0 < L' ∧
      ∀ x ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ R ∧ |x.2 - θ₀| ≤ Real.pi / 3},
      ∀ y ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ x.1 ≤ R ∧ |x.2 - θ₀| ≤ Real.pi / 3},
        dist (polarMap r x) (polarMap r y) ≤ L * dist x y ∧
        dist x y ≤ L' * dist (polarMap r x) (polarMap r y) := by
  obtain ⟨L, L', h1, h2, h3⟩ := h.exists_bilipschitz_uniform hL hR
  exact ⟨L, L', h1, h2, h3 θ₀⟩

/-! ### Smoothness and the derivative for `ρ > 0` -/

theorem isOpen_strip : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst

theorem contDiffOn_radius (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) :
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => radius r x.1 x.2) {x | 0 < x.1} :=
  (contDiffOn_const.sub contDiffOn_fst).mul hS

/-- The map `g` is smooth for `ρ > 0`. -/
theorem contDiffOn_polarMap
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) :
    ContDiffOn ℝ ∞ (polarMap r) {x | 0 < x.1} := by
  refine (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_radius hS)).mul ?_
  exact (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp).contDiffOn

theorem contDiffAt_polarMap
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : 0 < x.1) : ContDiffAt ℝ ∞ (polarMap r) x :=
  (contDiffOn_polarMap hS).contDiffAt (isOpen_strip.mem_nhds hx)

theorem hasFDerivAt_radius
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : 0 < x.1) : HasFDerivAt (fun x : ℝ × ℝ => radius r x.1 x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x) x :=
  (((contDiffOn_radius hS).contDiffAt (isOpen_strip.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt

theorem hasFDerivAt_polarMap
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : 0 < x.1) : HasFDerivAt (polarMap r) (fderiv ℝ (polarMap r) x) x :=
  ((contDiffAt_polarMap hS hx).differentiableAt (by simp)).hasFDerivAt

/-- With `R(ρ,θ) = (1-ρ) r(ρ,θ)` the derivative is `Dg v = (DR v + i R v₂) e^{iθ}`. -/
theorem fderiv_polarMap_apply
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : 0 < x.1) (v : ℝ × ℝ) : fderiv ℝ (polarMap r) x v =
      ((fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x v : ℝ) +
        (radius r x.1 x.2 * v.2 : ℝ) * I) * Complex.exp (x.2 * I) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => (radius r x.1 x.2 : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_radius hS hx)
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => (x.2 : ℂ) * I)
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight I) x :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight I).hasFDerivAt
  have h3 := h1.mul h2.cexp
  have h4 : HasFDerivAt (polarMap r) _ x := h3
  rw [h4.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply,
    smul_eq_mul, Complex.ofReal_mul]
  ring

/-- `|Dg v|² = (DR v)² + (R v₂)²`. -/
theorem norm_fderiv_polarMap_sq
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : 0 < x.1) (v : ℝ × ℝ) : ‖fderiv ℝ (polarMap r) x v‖ ^ 2 =
      fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x v ^ 2 + (radius r x.1 x.2 * v.2) ^ 2 := by
  rw [fderiv_polarMap_apply hS hx, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

/-- The partial derivative `∂R/∂ρ` is at most `-m/2`. -/
theorem fderiv_radius_radial_le (h : IsProfile r rH m)
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x (1, 0) ≤ -(m / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => ((t, x.2) : ℝ × ℝ)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h2 : HasDerivAt (fun t : ℝ => radius r t x.2)
      (fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x (1, 0)) x.1 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x : ℝ × ℝ => radius r x.1 x.2) x.1
      (hasFDerivAt_radius hS hx.1) h1
  rw [← h2.deriv]
  exact (h.deriv_le x.1 hx.1 hx.2 x.2).2

/-- The partial derivative `∂R/∂θ` is bounded by `K`. -/
theorem abs_fderiv_radius_angle_le
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo (0 : ℝ) 1) :
    |fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x (0, 1)| ≤ K := by
  have h1 : HasDerivAt (fun t : ℝ => ((x.1, t) : ℝ × ℝ)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have h2 : HasDerivAt (fun t : ℝ => radius r x.1 t)
      (fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x (0, 1)) x.2 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x : ℝ × ℝ => radius r x.1 x.2) x.2
      (hasFDerivAt_radius hS hx.1) h1
  rw [← h2.deriv]
  exact norm_deriv_le_of_lip' (f := fun t : ℝ => radius r x.1 t) K.coe_nonneg
    (Eventually.of_forall fun t => abs_radius_angle_sub_le hL ⟨hx.1.le, hx.2.le⟩ t x.2)

/-- The derivative lower bound: for `0 < ρ ≤ R < 1` the constant depends only on `m`, `K`, `R`. -/
theorem norm_le_fderiv_polarMap (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {R : ℝ} (hR : R < 1)
    {x : ℝ × ℝ} (hx : x.1 ∈ Ioc 0 R) (v : ℝ × ℝ) :
    ‖v‖ ≤ (2 / m * (1 + K / ((1 - R) * m)) + 1 / ((1 - R) * m)) *
      ‖fderiv ℝ (polarMap r) x v‖ := by
  have hm := h.pos
  have h1R : 0 < 1 - R := sub_pos.2 hR
  have ha : 0 < (1 - R) * m := mul_pos h1R hm
  have hx1 : x.1 ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt hR⟩
  have hsq := norm_fderiv_polarMap_sq hS hx.1 v
  set N := ‖fderiv ℝ (polarMap r) x v‖
  set A := fderiv ℝ (fun x : ℝ × ℝ => radius r x.1 x.2) x with hA
  have hN : 0 ≤ N := norm_nonneg _
  have h1 : |A v| ≤ N :=
    abs_le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_right (sq_nonneg _)) hN
  have h2 : |radius r x.1 x.2 * v.2| ≤ N :=
    abs_le_of_sq_le_sq (by rw [hsq]; exact le_add_of_nonneg_left (sq_nonneg _)) hN
  have h3 : |v.2| ≤ 1 / ((1 - R) * m) * N := by
    rw [one_div, le_inv_mul_iff₀ ha]
    refine le_trans ?_ h2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((h.le_radius hx.2 hR x.2).trans (le_abs_self _))
      (abs_nonneg _)
  have h4 : A v = v.1 * A (1, 0) + v.2 * A (0, 1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h5 : m / 2 ≤ |A (1, 0)| := by
    have := h.fderiv_radius_radial_le hS hx1
    rw [← hA] at this
    linarith [neg_abs_le (A (1, 0))]
  have h6 : |A (0, 1)| ≤ K := abs_fderiv_radius_angle_le hL hS hx1
  have h7 : m / 2 * |v.1| ≤ N + K * (1 / ((1 - R) * m) * N) := by
    calc
      _ ≤ |A (1, 0)| * |v.1| := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      _ = |A v - v.2 * A (0, 1)| := by rw [h4, add_sub_cancel_right, abs_mul, mul_comm]
      _ ≤ |A v| + |v.2 * A (0, 1)| := abs_sub _ _
      _ ≤ N + K * (1 / ((1 - R) * m) * N) := by
        rw [abs_mul, mul_comm |v.2|]
        gcongr
  have h8 : |v.1| ≤ 2 / m * (1 + K / ((1 - R) * m)) * N := by
    calc
      |v.1| = 2 / m * (m / 2 * |v.1|) := by field_simp
      _ ≤ 2 / m * (N + K * (1 / ((1 - R) * m) * N)) := by gcongr
      _ = _ := by ring
  have h9 : 0 ≤ 2 / m * (1 + K / ((1 - R) * m)) * N := by positivity
  have h10 : 0 ≤ 1 / ((1 - R) * m) * N := by positivity
  rw [add_mul]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    linarith
  · rw [Real.norm_eq_abs]
    linarith

/-! ### The inverse function theorem -/

/-- The derivative of `g` is an isomorphism for `0 < ρ < 1`. -/
theorem exists_equiv_fderiv (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : ℝ × ℝ}
    (hx : x.1 ∈ Ioo (0 : ℝ) 1) :
    ∃ D : (ℝ × ℝ) ≃L[ℝ] ℂ, HasFDerivAt (polarMap r) (D : ℝ × ℝ →L[ℝ] ℂ) x := by
  have hinj : Function.Injective (fderiv ℝ (polarMap r) x : ℝ × ℝ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := h.norm_le_fderiv_polarMap hL hS hx.2 ⟨hx.1, le_rfl⟩ v
    have h2 : fderiv ℝ (polarMap r) x v = 0 := hv
    rw [h2, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex]
  refine ⟨(LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv, ?_⟩
  have h3 : ((LinearMap.linearEquivOfInjective _ hinj hdim).toContinuousLinearEquiv :
      ℝ × ℝ →L[ℝ] ℂ) = fderiv ℝ (polarMap r) x := ContinuousLinearMap.ext fun _ => rfl
  rw [h3]
  exact hasFDerivAt_polarMap hS hx.1

/-- Near each point with `0 < ρ < 1` the map `g` is a smooth diffeomorphism onto an open set. -/
theorem exists_local_inverse (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU1 : ∀ x ∈ U, x.1 ∈ Ioo (0 : ℝ) 1) {x : ℝ × ℝ} (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ, x ∈ e.source ∧ e.source ⊆ U ∧
      ⇑e = polarMap r ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  obtain ⟨D, hD⟩ := h.exists_equiv_fderiv hL hS (hU1 x hx)
  have hc := contDiffAt_polarMap hS (hU1 x hx).1
  let e₀ := hc.toOpenPartialHomeomorph (polarMap r) hD (by simp)
  have he₀ : ⇑e₀ = polarMap r := rfl
  let e := e₀.restrOpen U hU
  have he : ⇑e = polarMap r := he₀
  have hsub : e.source ⊆ U := fun y hy => hy.2
  refine ⟨e, ⟨hc.mem_toOpenPartialHomeomorph_source hD (by simp), hx⟩, hsub, he, ?_, ?_⟩
  · rw [he]
    exact fun y hy => (contDiffAt_polarMap hS (hU1 y (hsub hy)).1).contDiffWithinAt
  · intro z hz
    have h1 := hU1 _ (hsub (e.map_target hz))
    obtain ⟨D', hD'⟩ := h.exists_equiv_fderiv hL hS h1
    refine (e.contDiffAt_symm hz (f₀' := D') ?_ ?_).contDiffWithinAt
    · rwa [he]
    · rw [he]
      exact contDiffAt_polarMap hS h1.1

/-- On an open set on which `g` is injective, `0 < ρ < 1`, the image is open and the inverse is
smooth on the whole image. -/
theorem exists_smooth_inverse (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hU1 : ∀ x ∈ U, x.1 ∈ Ioo (0 : ℝ) 1) (hinj : InjOn (polarMap r) U) :
    IsOpen (polarMap r '' U) ∧ ∃ g : ℂ → ℝ × ℝ, LeftInvOn g (polarMap r) U ∧
      ContDiffOn ℝ ∞ g (polarMap r '' U) := by
  have hg : LeftInvOn (Function.invFunOn (polarMap r) U) (polarMap r) U :=
    hinj.leftInvOn_invFunOn
  have hloc : ∀ x ∈ U, polarMap r '' U ∈ 𝓝 (polarMap r x) ∧
      ContDiffAt ℝ ∞ (Function.invFunOn (polarMap r) U) (polarMap r x) := by
    intro x hx
    obtain ⟨e, hxe, hsub, he, -, hsymm⟩ := h.exists_local_inverse hL hS hU hU1 hx
    have ht : e.target ∈ 𝓝 (polarMap r x) := by
      rw [← he]
      exact e.open_target.mem_nhds (e.map_source hxe)
    have hinv : ∀ z ∈ e.target, polarMap r (e.symm z) = z := by
      intro z hz
      rw [← he]
      exact e.right_inv hz
    refine ⟨mem_of_superset ht fun z hz => ⟨e.symm z, hsub (e.map_target hz), hinv z hz⟩, ?_⟩
    refine (hsymm.contDiffAt ht).congr_of_eventuallyEq ?_
    filter_upwards [ht] with z hz
    conv_lhs => rw [← hinv z hz]
    exact hg (hsub (e.map_target hz))
  refine ⟨isOpen_iff_mem_nhds.2 ?_, _, hg, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hloc x hx).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (hloc x hx).2.contDiffWithinAt

/-- The map `g` is injective on each sector of opening `2π`. -/
theorem injOn_polarMap_sector (h : IsProfile r rH m) (θ₁ : ℝ) :
    InjOn (polarMap r) (Ico 0 1 ×ˢ Ioo θ₁ (θ₁ + 2 * Real.pi)) := by
  rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩ ⟨ρ', θ'⟩ ⟨hρ', hθ'⟩ he
  obtain ⟨h1, n, hn⟩ := (h.polarMap_eq_iff hρ hρ').1 he
  have hpi : 0 < 2 * Real.pi := by positivity
  have hθ1 : θ₁ < θ ∧ θ < θ₁ + 2 * Real.pi := hθ
  have hθ2 : θ₁ < θ' ∧ θ' < θ₁ + 2 * Real.pi := hθ'
  have h2 : (n : ℝ) < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
    linarith
  have h3 : (-1 : ℝ) < n := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
    linarith
  have h4 : n = 0 := by
    have h5 : n < 1 := by exact_mod_cast h2
    have h6 : -1 < n := by exact_mod_cast h3
    omega
  rw [h4, Int.cast_zero, zero_mul, add_zero] at hn
  exact Prod.ext h1 hn

/-- Proposition 4.1, Step 2: on each open sector of opening `2π` the map `g` is smooth for
`0 < ρ < 1`, its image is open, and it has a smooth inverse there. -/
theorem exists_smooth_inverse_sector (h : IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) (θ₁ : ℝ) :
    ContDiffOn ℝ ∞ (polarMap r) (Ioo 0 1 ×ˢ Ioo θ₁ (θ₁ + 2 * Real.pi)) ∧
      IsOpen (polarMap r '' (Ioo 0 1 ×ˢ Ioo θ₁ (θ₁ + 2 * Real.pi))) ∧
      ∃ g : ℂ → ℝ × ℝ,
        LeftInvOn g (polarMap r) (Ioo 0 1 ×ˢ Ioo θ₁ (θ₁ + 2 * Real.pi)) ∧
        ContDiffOn ℝ ∞ g (polarMap r '' (Ioo 0 1 ×ˢ Ioo θ₁ (θ₁ + 2 * Real.pi))) :=
  ⟨(contDiffOn_polarMap hS).mono fun _ hx => hx.1.1,
    h.exists_smooth_inverse hL hS (isOpen_Ioo.prod isOpen_Ioo) (fun _ hx => hx.1)
      ((h.injOn_polarMap_sector θ₁).mono (prod_mono_left Ioo_subset_Ico_self))⟩

end IsProfile

end InsideOut
end Elastic
