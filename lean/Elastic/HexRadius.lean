-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- HexRadius.lean - the radial function of the hexagon in Proposition 4.1, Step 2.
-- version 0.10 - Bounds, Lipschitz estimate, period, ray description and the profile.
public import Elastic.Definitions
public import Elastic.HexLattice
public import Elastic.RadialProfile

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff
namespace Elastic

/-- The real scalar product of `exp (iθ)` with the normal `exp (-iπ/3) ^ k * a` of the `k`-th side. -/
def hexTerm (a : ℂ) (k : ℕ) (θ : ℝ) : ℝ :=
  (Complex.exp (θ * Complex.I) * (starRingEnd ℂ)
    (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re

/-- The maximum of the six scalar products. -/
def hexDenom (a : ℂ) (θ : ℝ) : ℝ :=
  (Finset.range 6).sup' ⟨0, by simp⟩ (fun k => hexTerm a k θ)

/-- For nonzero a, the radial function of the hexagon in direction θ. -/
def hexRadius (a : ℂ) (θ : ℝ) : ℝ := ‖a‖ ^ 2 / 2 / hexDenom a θ

/-- The six inequalities define a hexagon for nonzero a. -/
def hexagon (a : ℂ) : Set ℂ :=
  {z : ℂ | ∀ k < 6, (z * (starRingEnd ℂ)
    (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re ≤ ‖a‖ ^ 2 / 2}

/-! ### The six scalar products -/

theorem hexTerm_eq (a : ℂ) (k : ℕ) (θ : ℝ) :
    hexTerm a k θ = a.re * Real.cos (θ + k * (Real.pi / 3)) +
      a.im * Real.sin (θ + k * (Real.pi / 3)) := by
  have h : Complex.exp (θ * Complex.I) * (starRingEnd ℂ)
      (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a) =
      Complex.exp (((θ + k * (Real.pi / 3) : ℝ) : ℂ) * Complex.I) * (starRingEnd ℂ) a := by
    rw [map_mul, map_pow, ← Complex.exp_conj, ← Complex.exp_natCast_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring
  rw [hexTerm, h, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem hexTerm_succ (a : ℂ) (k : ℕ) (θ : ℝ) :
    hexTerm a (k + 1) θ = hexTerm a k (θ + Real.pi / 3) := by
  rw [hexTerm_eq, hexTerm_eq]
  have h : θ + ((k + 1 : ℕ) : ℝ) * (Real.pi / 3) =
      θ + Real.pi / 3 + k * (Real.pi / 3) := by push_cast; ring
  rw [h]

theorem hexTerm_add_six (a : ℂ) (k : ℕ) (θ : ℝ) : hexTerm a (k + 6) θ = hexTerm a k θ := by
  rw [hexTerm_eq, hexTerm_eq]
  have h : θ + ((k + 6 : ℕ) : ℝ) * (Real.pi / 3) =
      θ + k * (Real.pi / 3) + 2 * Real.pi := by push_cast; ring
  rw [h, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hexTerm_add_three (a : ℂ) (k : ℕ) (θ : ℝ) :
    hexTerm a (k + 3) θ = -hexTerm a k θ := by
  rw [hexTerm_eq, hexTerm_eq]
  have h : θ + ((k + 3 : ℕ) : ℝ) * (Real.pi / 3) =
      θ + k * (Real.pi / 3) + Real.pi := by push_cast; ring
  rw [h, Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem norm_hexNormal (a : ℂ) (k : ℕ) :
    ‖(starRingEnd ℂ) (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)‖ = ‖a‖ := by
  have h := norm_hexRoot
  rw [hexRoot] at h
  rw [Complex.norm_conj, norm_mul, norm_pow, h, one_pow, one_mul]

theorem hexTerm_le_norm (a : ℂ) (k : ℕ) (θ : ℝ) : hexTerm a k θ ≤ ‖a‖ := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_hexNormal, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Each scalar product is Lipschitz in the angle with constant `‖a‖`. -/
theorem hexTerm_le_add (a : ℂ) (k : ℕ) (θ φ : ℝ) :
    hexTerm a k θ ≤ hexTerm a k φ + ‖a‖ * |θ - φ| := by
  have h : hexTerm a k θ - hexTerm a k φ ≤ ‖a‖ * |θ - φ| := by
    rw [hexTerm, hexTerm, ← Complex.sub_re, ← sub_mul]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_hexNormal, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    have h1 : Complex.exp (θ * Complex.I) - Complex.exp (φ * Complex.I) =
        Complex.exp (φ * Complex.I) * (Complex.exp (Complex.I * ((θ - φ : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  linarith

/-! ### The maximum -/

theorem hexTerm_le_hexDenom (a : ℂ) {k : ℕ} (hk : k < 6) (θ : ℝ) :
    hexTerm a k θ ≤ hexDenom a θ :=
  Finset.le_sup' (fun k => hexTerm a k θ) (Finset.mem_range.2 hk)

theorem hexDenom_le {a : ℂ} {θ M : ℝ} (h : ∀ k < 6, hexTerm a k θ ≤ M) : hexDenom a θ ≤ M :=
  Finset.sup'_le _ _ fun k hk => h k (Finset.mem_range.1 hk)

theorem exists_hexTerm_eq_hexDenom (a : ℂ) (θ : ℝ) :
    ∃ k < 6, hexDenom a θ = hexTerm a k θ := by
  obtain ⟨k, hk, h⟩ := Finset.exists_mem_eq_sup' (s := Finset.range 6) ⟨0, by simp⟩
    (fun k => hexTerm a k θ)
  exact ⟨k, Finset.mem_range.1 hk, h⟩

theorem hexDenom_le_norm (a : ℂ) (θ : ℝ) : hexDenom a θ ≤ ‖a‖ :=
  hexDenom_le fun k _ => hexTerm_le_norm a k θ

/-- For nonzero a some side normal makes an angle of at most π/6 with the ray. -/
theorem le_hexDenom (a : ℂ) (θ : ℝ) : √3 / 2 * ‖a‖ ≤ hexDenom a θ := by
  set p := a.re * Real.cos θ + a.im * Real.sin θ with hp
  set q := a.im * Real.cos θ - a.re * Real.sin θ with hq
  have h3 : √3 * √3 = (3 : ℝ) := sqrt_three_mul_self
  have t0 : hexTerm a 0 θ = p := by
    rw [hexTerm_eq, Nat.cast_zero, zero_mul, add_zero]
  have t1 : hexTerm a 1 θ = p / 2 + √3 / 2 * q := by
    rw [hexTerm_eq, Nat.cast_one, one_mul, Real.cos_add, Real.sin_add, Real.cos_pi_div_three,
      Real.sin_pi_div_three, hp, hq]
    ring
  have t5 : hexTerm a 5 θ = p / 2 - √3 / 2 * q := by
    have h : θ + ((5 : ℕ) : ℝ) * (Real.pi / 3) = θ - Real.pi / 3 + 2 * Real.pi := by
      push_cast; ring
    rw [hexTerm_eq, h, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three, hp, hq]
    ring
  have t2 : hexTerm a 2 θ = -(p / 2 - √3 / 2 * q) := by
    rw [← t5, hexTerm_add_three a 2 θ, neg_neg]
  have t3 : hexTerm a 3 θ = -p := by rw [← t0, hexTerm_add_three a 0 θ]
  have t4 : hexTerm a 4 θ = -(p / 2 + √3 / 2 * q) := by rw [← t1, hexTerm_add_three a 1 θ]
  have d0 := hexTerm_le_hexDenom a (k := 0) (by norm_num) θ
  have d1 := hexTerm_le_hexDenom a (k := 1) (by norm_num) θ
  have d2 := hexTerm_le_hexDenom a (k := 2) (by norm_num) θ
  have d3 := hexTerm_le_hexDenom a (k := 3) (by norm_num) θ
  have d4 := hexTerm_le_hexDenom a (k := 4) (by norm_num) θ
  have d5 := hexTerm_le_hexDenom a (k := 5) (by norm_num) θ
  rw [t0] at d0
  rw [t1] at d1
  rw [t2] at d2
  rw [t3] at d3
  rw [t4] at d4
  rw [t5] at d5
  have hD : 0 ≤ hexDenom a θ := by linarith
  have hsum : ‖a‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hp, hq]
    linear_combination -(a.re ^ 2 + a.im ^ 2) * Real.sin_sq_add_cos_sq θ
  have h1 : |p| ≤ hexDenom a θ := abs_le.2 ⟨by linarith, d0⟩
  have h2 : √3 * |q| ≤ 2 * hexDenom a θ - |p| := by
    rcases abs_cases p with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases abs_cases q with ⟨e2, -⟩ | ⟨e2, -⟩ <;>
      rw [e1, e2] <;> linarith
  have h4 : 3 * q ^ 2 ≤ (2 * hexDenom a θ - |p|) ^ 2 := by
    have h5 := pow_le_pow_left₀ (by positivity) h2 2
    have h6 : (√3 * |q|) ^ 2 = 3 * q ^ 2 := by
      rw [mul_pow, sq_abs, sq (√3), h3]
    rwa [h6] at h5
  have h7 : 3 * ‖a‖ ^ 2 ≤ 4 * hexDenom a θ ^ 2 := by
    have h8 : |p| * |p| ≤ hexDenom a θ * |p| := mul_le_mul_of_nonneg_right h1 (abs_nonneg p)
    have h9 : |p| * |p| = p ^ 2 := by rw [abs_mul_abs_self, sq]
    nlinarith
  refine (sq_le_sq₀ (by positivity) hD).mp ?_
  have h10 : (√3 / 2 * ‖a‖) ^ 2 = 3 * ‖a‖ ^ 2 / 4 := by
    rw [mul_pow, div_pow, sq (√3), h3]
    ring
  rw [h10]
  linarith

/-- The denominator is positive, uniformly in the angle by `le_hexDenom`. -/
theorem hexDenom_pos {a : ℂ} (ha : a ≠ 0) (θ : ℝ) : 0 < hexDenom a θ := by
  have h : 0 < ‖a‖ := norm_pos_iff.2 ha
  exact lt_of_lt_of_le (by positivity) (le_hexDenom a θ)

theorem hexDenom_periodic (a : ℂ) : Function.Periodic (hexDenom a) (Real.pi / 3) := by
  intro θ
  refine le_antisymm (hexDenom_le fun k hk => ?_) (hexDenom_le fun k hk => ?_)
  · rw [← hexTerm_succ]
    rcases Nat.lt_or_ge (k + 1) 6 with h | h
    · exact hexTerm_le_hexDenom a h θ
    · obtain rfl : k = 5 := by omega
      rw [show 5 + 1 = 0 + 6 from rfl, hexTerm_add_six]
      exact hexTerm_le_hexDenom a (by norm_num) θ
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [← hexTerm_add_six, show 0 + 6 = 5 + 1 from rfl, hexTerm_succ]
      exact hexTerm_le_hexDenom a (by norm_num) _
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hexTerm_succ]
      exact hexTerm_le_hexDenom a (by omega) _

theorem hexDenom_le_add (a : ℂ) (θ φ : ℝ) :
    hexDenom a θ ≤ hexDenom a φ + ‖a‖ * |θ - φ| :=
  hexDenom_le fun k hk => (hexTerm_le_add a k θ φ).trans
    (by linarith [hexTerm_le_hexDenom a hk φ])

/-! ### The radial function -/

theorem hexRadius_pos {a : ℂ} (ha : a ≠ 0) (θ : ℝ) : 0 < hexRadius a θ := by
  have h : 0 < ‖a‖ := norm_pos_iff.2 ha
  exact div_pos (by positivity) (hexDenom_pos ha θ)

theorem hexRadius_periodic (a : ℂ) : Function.Periodic (hexRadius a) (Real.pi / 3) := by
  intro θ
  rw [hexRadius, hexRadius, hexDenom_periodic a θ]

theorem half_norm_le_hexRadius {a : ℂ} (ha : a ≠ 0) (θ : ℝ) : ‖a‖ / 2 ≤ hexRadius a θ := by
  rw [hexRadius, le_div_iff₀ (hexDenom_pos ha θ)]
  have h := mul_le_mul_of_nonneg_left (hexDenom_le_norm a θ)
    (show 0 ≤ ‖a‖ / 2 by positivity)
  linarith

/-- The distance from the centre to the corners bounds the radial function. -/
theorem hexRadius_le {a : ℂ} (ha : a ≠ 0) (θ : ℝ) : hexRadius a θ ≤ ‖a‖ / √3 := by
  have h3 : √3 * √3 = (3 : ℝ) := sqrt_three_mul_self
  have h : 0 < √3 := by positivity
  rw [hexRadius, div_le_div_iff₀ (hexDenom_pos ha θ) h]
  have h1 := mul_le_mul_of_nonneg_left (le_hexDenom a θ) (norm_nonneg a)
  linarith

/-- The minimum `‖a‖ / 2` is attained in the direction of the normal `a`. -/
theorem hexRadius_arg {a : ℂ} (ha : a ≠ 0) : hexRadius a a.arg = ‖a‖ / 2 := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  have h : hexDenom a a.arg = ‖a‖ := by
    refine le_antisymm (hexDenom_le_norm a _) ?_
    have h0 := hexTerm_le_hexDenom a (k := 0) (by norm_num) a.arg
    rw [hexTerm_eq, Nat.cast_zero, zero_mul, add_zero, Complex.cos_arg ha,
      Complex.sin_arg] at h0
    have h1 : a.re * (a.re / ‖a‖) + a.im * (a.im / ‖a‖) = ‖a‖ := by
      have h2 : ‖a‖ ^ 2 = a.re * a.re + a.im * a.im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp
      linarith
    rwa [h1] at h0
  rw [hexRadius, h]
  field_simp

theorem lipschitzWith_hexRadius {a : ℂ} (ha : a ≠ 0) :
    LipschitzWith (Real.toNNReal (2 / 3 * ‖a‖)) (hexRadius a) := by
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine LipschitzWith.of_le_add_mul _ fun θ φ => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have h1 := hexDenom_pos ha θ
  have h2 := hexDenom_pos ha φ
  have h3 : 3 / 4 * ‖a‖ ^ 2 ≤ hexDenom a θ * hexDenom a φ := by
    have h := mul_le_mul (le_hexDenom a θ) (le_hexDenom a φ) (by positivity) h1.le
    have h' : √3 / 2 * ‖a‖ * (√3 / 2 * ‖a‖) = 3 / 4 * ‖a‖ ^ 2 := by
      linear_combination ‖a‖ ^ 2 / 4 * sqrt_three_mul_self
    rwa [h'] at h
  have h4 : hexDenom a φ - hexDenom a θ ≤ ‖a‖ * |θ - φ| := by
    have h := hexDenom_le_add a φ θ
    rw [abs_sub_comm] at h
    linarith
  have h5 : hexRadius a θ - hexRadius a φ =
      ‖a‖ ^ 2 / 2 * (hexDenom a φ - hexDenom a θ) / (hexDenom a θ * hexDenom a φ) := by
    rw [hexRadius, hexRadius]
    field_simp
  have h6 : hexRadius a θ - hexRadius a φ ≤ 2 / 3 * ‖a‖ * |θ - φ| := by
    rw [h5, div_le_iff₀ (mul_pos h1 h2)]
    calc
      _ ≤ ‖a‖ ^ 2 / 2 * (‖a‖ * |θ - φ|) := by gcongr
      _ = 2 / 3 * ‖a‖ * |θ - φ| * (3 / 4 * ‖a‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  linarith

theorem re_ray_mul (a : ℂ) (k : ℕ) (R θ : ℝ) :
    ((R * Complex.exp (θ * Complex.I)) * (starRingEnd ℂ)
      (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re = R * hexTerm a k θ := by
  rw [mul_assoc, Complex.re_ofReal_mul, hexTerm]

/-- The ray in the direction `θ` meets the hexagon exactly in the radii up to `r_H(θ)`. -/
theorem ray_mem_hexagon_iff {a : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    (R * Complex.exp (θ * Complex.I) : ℂ) ∈ hexagon a ↔ R ≤ hexRadius a θ := by
  rw [hexRadius, le_div_iff₀ (hexDenom_pos ha θ)]
  constructor
  · intro h
    obtain ⟨k, hk, hmax⟩ := exists_hexTerm_eq_hexDenom a θ
    have h1 := h k hk
    rwa [re_ray_mul, ← hmax] at h1
  · intro h k hk
    rw [re_ray_mul]
    exact (mul_le_mul_of_nonneg_left (hexTerm_le_hexDenom a hk θ) hR).trans h

theorem isClosed_hexagon (a : ℂ) : IsClosed (hexagon a) := by
  have h : hexagon a = ⋂ k : ℕ, ⋂ _ : k < 6, {z : ℂ | (z * (starRingEnd ℂ)
      (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re ≤ ‖a‖ ^ 2 / 2} := by
    ext z
    simp only [hexagon, Set.mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_le (Complex.continuous_re.comp (continuous_id.mul continuous_const))
      continuous_const

/-- The boundary point of the hexagon on the ray in the direction `θ` has the radius `r_H(θ)`. -/
theorem ray_mem_frontier_hexagon_iff {a : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    (R * Complex.exp (θ * Complex.I) : ℂ) ∈ frontier (hexagon a) ↔ R = hexRadius a θ := by
  rw [(isClosed_hexagon a).frontier_eq, Set.mem_sdiff, ray_mem_hexagon_iff ha hR]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have hlt : R < hexRadius a θ := lt_of_le_of_ne h1 hne
    refine h2 (mem_interior.2 ⟨⋂ k ∈ Finset.range 6, {z : ℂ | (z * (starRingEnd ℂ)
      (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re < ‖a‖ ^ 2 / 2}, ?_, ?_, ?_⟩)
    · intro z hz k hk
      exact (mem_iInter₂.1 hz k (Finset.mem_range.2 hk)).le
    · exact isOpen_biInter_finset fun k _ =>
        isOpen_lt (Complex.continuous_re.comp (continuous_id.mul continuous_const))
          continuous_const
    · refine mem_iInter₂.2 fun k hk => ?_
      rw [Set.mem_ofPred_eq, re_ray_mul]
      rw [hexRadius, lt_div_iff₀ (hexDenom_pos ha θ)] at hlt
      exact (mul_le_mul_of_nonneg_left
        (hexTerm_le_hexDenom a (Finset.mem_range.1 hk) θ) hR).trans_lt hlt
  · intro h
    refine ⟨h.le, fun hint => ?_⟩
    have hcont : Continuous fun t : ℝ => (t * Complex.exp (θ * Complex.I) : ℂ) := by fun_prop
    have hnhds : ∀ᶠ t : ℝ in 𝓝 R, (t * Complex.exp (θ * Complex.I) : ℂ) ∈ hexagon a :=
      hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.1 hint)
    obtain ⟨t, ht, htR⟩ :=
      ((hnhds.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi R))).exists
    have htR' : R < t := htR
    have h1 := (ray_mem_hexagon_iff ha (hR.trans htR'.le) θ).1 ht
    linarith

/-! ### The radial profile of the hexagon -/

/-- `exists_radialProfile` for the hexagon of a nonzero vector, with `m = ‖a‖ / 2`. -/
theorem exists_radialProfile_hexagon {a : ℂ} (ha : a ≠ 0) :
    ∃ r : ℝ → ℝ → ℝ,
      (∀ θ, r 0 θ = hexRadius a θ) ∧ (∀ ρ θ, ‖a‖ / 2 ≤ r ρ θ) ∧
      (∀ ρ, 1 / 2 ≤ ρ → ∀ θ, r ρ θ = ‖a‖ / 2) ∧
      (∀ ρ, Function.Periodic (r ρ) (Real.pi / 3)) ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} ∧
      ∀ ρ, 0 < ρ → ρ < 1 → ∀ θ, DifferentiableAt ℝ (fun t => (1 - t) * r t θ) ρ ∧
        deriv (fun t => (1 - t) * r t θ) ρ ≤ -(‖a‖ / 2 / 2) :=
  exists_radialProfile (lipschitzWith_hexRadius ha) (half_pos (norm_pos_iff.2 ha))
    (half_norm_le_hexRadius ha) (hexRadius_periodic a)

/-- Proposition 4.1, Step 2, for a lattice: the Voronoi cell of a nontrivial discrete subgroup
that is invariant under the rotation through `-π/3` is described by the radial function
`r_H` of a shortest vector `a`, with minimum `‖a‖ / 2`, and `r_H` extends to a profile with
the stated properties. -/
theorem hexagonal_lattice_radialProfile (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * Complex.I) * z ∈ Λ) :
    ∃ a ∈ Λ, a ≠ 0 ∧ (∀ z ∈ Λ, z ≠ 0 → ‖a‖ ≤ ‖z‖) ∧
      (∀ z ∈ Λ, ∃! mn : ℤ × ℤ,
        z = mn.1 • a + mn.2 • (Complex.exp (-(Real.pi / 3) * Complex.I) * a)) ∧
      {z : ℂ | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖} = hexagon a ∧
      (∀ R θ : ℝ, 0 ≤ R →
        ((R * Complex.exp (θ * Complex.I) : ℂ) ∈ {z : ℂ | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖} ↔
          R ≤ hexRadius a θ)) ∧
      (∀ R θ : ℝ, 0 ≤ R →
        ((R * Complex.exp (θ * Complex.I) : ℂ) ∈ frontier {z : ℂ | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖} ↔
          R = hexRadius a θ)) ∧
      (∃ L : ℝ≥0, LipschitzWith L (hexRadius a)) ∧
      Function.Periodic (hexRadius a) (Real.pi / 3) ∧
      (∀ θ, ‖a‖ / 2 ≤ hexRadius a θ) ∧ (∃ θ, hexRadius a θ = ‖a‖ / 2) ∧
      ∃ r : ℝ → ℝ → ℝ,
        (∀ θ, r 0 θ = hexRadius a θ) ∧ (∀ ρ θ, ‖a‖ / 2 ≤ r ρ θ) ∧
        (∀ ρ, 1 / 2 ≤ ρ → ∀ θ, r ρ θ = ‖a‖ / 2) ∧
        (∀ ρ, Function.Periodic (r ρ) (Real.pi / 3)) ∧
        (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
        ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} ∧
        ∀ ρ, 0 < ρ → ρ < 1 → ∀ θ, DifferentiableAt ℝ (fun t => (1 - t) * r t θ) ρ ∧
          deriv (fun t => (1 - t) * r t θ) ρ ≤ -(‖a‖ / 2 / 2) := by
  obtain ⟨a, haΛ, ha0, hshort, hbasis, hcell⟩ := hexagonal_lattice Λ hΛ hR
  have hhex : {z : ℂ | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖} = hexagon a := hcell
  refine ⟨a, haΛ, ha0, hshort, hbasis, hhex, fun R θ h => ?_, fun R θ h => ?_,
    ⟨_, lipschitzWith_hexRadius ha0⟩, hexRadius_periodic a, half_norm_le_hexRadius ha0,
    ⟨a.arg, hexRadius_arg ha0⟩, exists_radialProfile_hexagon ha0⟩
  · rw [hhex]
    exact ray_mem_hexagon_iff ha0 h θ
  · rw [hhex]
    exact ray_mem_frontier_hexagon_iff ha0 h θ

end Elastic
