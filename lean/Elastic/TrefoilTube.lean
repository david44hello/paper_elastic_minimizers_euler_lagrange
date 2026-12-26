-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Trefoil

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ComplexConjugate ContDiff

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### Transversality along the knot -/

theorem hasFDerivAt_poly (x : ℂ × ℂ) :
    HasFDerivAt poly ((2 * x.1) • ContinuousLinearMap.fst ℝ ℂ ℂ +
      (3 * x.2 ^ 2) • ContinuousLinearMap.snd ℝ ℂ ℂ) x := by
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => x.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℂ × ℂ => x.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) x := hasFDerivAt_snd
  exact ((h1.pow 2).add (h2.pow 3)).congr_fderiv (by simp)

theorem knot_ne_zero {x : ℂ × ℂ} (hx : x ∈ knot) : x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hx
  unfold threeSphere at h1
  unfold poly at h2
  rw [mem_ofPred_eq] at h1
  constructor
  · intro h
    rw [h] at h2
    have h3 : x.2 = 0 := by simpa using h2
    rw [h, h3] at h1; simp at h1
  · intro h
    rw [h] at h2
    have h3 : x.1 = 0 := by simpa using h2
    rw [h, h3] at h1; simp at h1

/-- The restriction of `f` to the sphere has rank two along the knot: every complex number is
the derivative of `f` in a direction tangent to the sphere. -/
theorem poly_submersion {x : ℂ × ℂ} (hx : x ∈ knot) (w : ℂ) :
    ∃ h : ℂ × ℂ, (conj x.1 * h.1 + conj x.2 * h.2).re = 0 ∧ fderiv ℝ poly x h = w := by
  obtain ⟨h1, h2⟩ := knot_ne_zero hx
  have hq : 0 < 3 * ‖x.1‖ ^ 2 + 2 * ‖x.2‖ ^ 2 := by positivity
  set q := 3 * ‖x.1‖ ^ 2 + 2 * ‖x.2‖ ^ 2 with hqdef
  let c : ℝ := (conj x.1 * (w / (2 * x.1))).re / q
  refine ⟨(w / (2 * x.1) - c * (3 * x.1), -c * (2 * x.2)), ?_, ?_⟩
  · have h3 : conj x.1 * (w / (2 * x.1) - c * (3 * x.1)) + conj x.2 * (-c * (2 * x.2)) =
        conj x.1 * (w / (2 * x.1)) - ((c * q : ℝ) : ℂ) := by
      have h4 := Complex.conj_mul' x.1
      have h5 := Complex.conj_mul' x.2
      rw [hqdef]
      push_cast
      rw [← h4, ← h5]
      ring
    rw [h3, Complex.sub_re, Complex.ofReal_re]
    simp only [c]
    rw [div_mul_cancel₀ _ hq.ne', sub_self]
  · rw [(hasFDerivAt_poly x).fderiv]
    have h4 : x.1 ^ 2 + x.2 ^ 3 = 0 := hx.2
    change 2 * x.1 * (w / (2 * x.1) - c * (3 * x.1)) + 3 * x.2 ^ 2 * (-c * (2 * x.2)) = w
    have h5 : 2 * x.1 * (w / (2 * x.1)) = w := by field_simp
    linear_combination h5 - 6 * c * h4

/-! ### The circle action -/

/-- The action `z · (u,v) = (z³u, z²v)`. The flow is the action of `e^{it/6}`. -/
def act (z : ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (z ^ 3 * x.1, z ^ 2 * x.2)

@[fun_prop]
theorem continuous_act : Continuous fun q : ℂ × (ℂ × ℂ) => act q.1 q.2 := by
  unfold act; fun_prop

@[simp] theorem act_one (x : ℂ × ℂ) : act 1 x = x := by simp [act]

theorem act_mul (a b : ℂ) (x : ℂ × ℂ) : act (a * b) x = act a (act b x) := by
  unfold act; ext1 <;> ring

theorem poly_act (z : ℂ) (x : ℂ × ℂ) : poly (act z x) = z ^ 6 * poly x := by
  unfold poly act; ring

theorem flow_eq_act (t : ℝ) (x : ℂ × ℂ) :
    flow t x = act (Complex.exp ((t / 6 : ℝ) * I)) x := by
  unfold flow act
  have h3 : ((3 : ℕ) : ℂ) * (((t / 6 : ℝ) : ℂ) * I) = ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have h2 : ((2 : ℕ) : ℂ) * (((t / 6 : ℝ) : ℂ) * I) = ((t / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, h3, h2]

theorem act_mem_threeSphere {z : ℂ} (hz : ‖z‖ = 1) {x : ℂ × ℂ} :
    act z x ∈ threeSphere ↔ x ∈ threeSphere := by
  simp only [threeSphere, act, mem_ofPred_eq, norm_mul, norm_pow, hz, one_pow, one_mul]

/-- The unit phase of u times the conjugate of v, set to zero when uv = 0.
The action rotates this phase once. -/
def phase (x : ℂ × ℂ) : ℂ := x.1 * conj x.2 / (‖x.1 * conj x.2‖ : ℂ)

theorem phase_act {z : ℂ} (hz : ‖z‖ = 1) (x : ℂ × ℂ) : phase (act z x) = z * phase x := by
  have h1 : z * conj z = 1 := by rw [Complex.mul_conj', hz]; simp
  have h2 : z ^ 3 * x.1 * conj (z ^ 2 * x.2) = z * (x.1 * conj x.2) := by
    rw [map_mul, map_pow]
    linear_combination (z * x.1 * conj x.2) * (z * conj z + 1) * h1
  unfold phase act
  simp only [h2]
  rw [norm_mul, hz, one_mul, mul_div_assoc]

theorem norm_phase {x : ℂ × ℂ} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) : ‖phase x‖ = 1 := by
  have h : x.1 * conj x.2 ≠ 0 := mul_ne_zero h1 ((map_ne_zero _).mpr h2)
  unfold phase
  rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem continuousAt_phase {x : ℂ × ℂ} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) : ContinuousAt phase x := by
  have h : x.1 * conj x.2 ≠ 0 := mul_ne_zero h1 ((map_ne_zero _).mpr h2)
  have hc : Continuous fun x : ℂ × ℂ => x.1 * conj x.2 :=
    continuous_fst.mul (Complex.continuous_conj.comp continuous_snd)
  refine ContinuousAt.div hc.continuousAt
    (Complex.continuous_ofReal.comp hc.norm).continuousAt ?_
  exact_mod_cast norm_ne_zero_iff.mpr h

/-! ### The slice `phase = 1` -/

/-- For 0 < ‖v‖ < 1, the point of the sphere with second coordinate v and phase one. -/
def lift (v : ℂ) : ℂ × ℂ := (((√(1 - ‖v‖ ^ 2) / ‖v‖ : ℝ) : ℂ) * v, v)

/-- The function `f` in the coordinate `v` of the slice. -/
def slicePoly (v : ℂ) : ℂ := v * (conj v)⁻¹ - v ^ 2 + v ^ 3

theorem lift_mem {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ ≤ 1) : lift v ∈ threeSphere := by
  have h2 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h3 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  simp only [threeSphere, lift, mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, div_pow, Real.sq_sqrt h3]
  field_simp
  ring

theorem poly_lift {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ ≤ 1) : poly (lift v) = slicePoly v := by
  have h2 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have h3 : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h4 : conj v ≠ 0 := (map_ne_zero _).mpr h0
  have h5 := Complex.conj_mul' v
  have h6 : (((√(1 - ‖v‖ ^ 2) / ‖v‖ : ℝ) : ℂ)) ^ 2 = (1 - (‖v‖ : ℂ) ^ 2) / (‖v‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt h3]
    push_cast; ring
  unfold poly lift slicePoly
  simp only [mul_pow, h6]
  rw [← h5]
  field_simp

theorem lift_ne_zero {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) : (lift v).1 ≠ 0 := by
  have h2 : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have h3 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith
  refine mul_ne_zero ?_ h0
  exact_mod_cast (div_pos (Real.sqrt_pos.mpr h3) h2).ne'

theorem phase_lift {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) : phase (lift v) = 1 := by
  have h2 : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have h3 : 0 < 1 - ‖v‖ ^ 2 := by nlinarith
  have h4 : 0 < √(1 - ‖v‖ ^ 2) / ‖v‖ * ‖v‖ ^ 2 := by
    have := Real.sqrt_pos.mpr h3
    positivity
  have h5 : (lift v).1 * conj (lift v).2 = ((√(1 - ‖v‖ ^ 2) / ‖v‖ * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    unfold lift
    simp only
    rw [mul_assoc, Complex.mul_conj']
    push_cast; ring
  unfold phase
  rw [h5, Complex.norm_real, Real.norm_of_nonneg h4.le, div_self]
  exact_mod_cast h4.ne'

theorem eq_lift {x : ℂ × ℂ} (hx : x ∈ threeSphere) (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0)
    (hp : phase x = 1) : x = lift x.2 := by
  have h : x.1 * conj x.2 ≠ 0 := mul_ne_zero h1 ((map_ne_zero _).mpr h2)
  have h3 : x.1 * conj x.2 = (‖x.1‖ : ℂ) * ‖x.2‖ := by
    unfold phase at hp
    rw [div_eq_one_iff_eq (by exact_mod_cast norm_ne_zero_iff.mpr h)] at hp
    rw [hp, norm_mul, Complex.norm_conj]
    simp
  have h4 : (‖x.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h2
  have h5 : √(1 - ‖x.2‖ ^ 2) = ‖x.1‖ := by
    have h6 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
    rw [show 1 - ‖x.2‖ ^ 2 = ‖x.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
  ext1
  · change x.1 = ((√(1 - ‖x.2‖ ^ 2) / ‖x.2‖ : ℝ) : ℂ) * x.2
    rw [h5]
    have h7 := Complex.conj_mul' x.2
    have h8 : x.1 * (‖x.2‖ : ℂ) ^ 2 = (‖x.1‖ : ℂ) * ‖x.2‖ * x.2 := by
      rw [← h7, ← h3]; ring
    push_cast
    field_simp
    apply mul_right_cancel₀ h4
    linear_combination h8
  · rfl

theorem snd_norm_lt {x : ℂ × ℂ} (hx : x ∈ threeSphere) (h1 : x.1 ≠ 0) : ‖x.2‖ < 1 := by
  have h2 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
  have h3 : 0 < ‖x.1‖ := norm_pos_iff.mpr h1
  by_contra h
  nlinarith [not_lt.mp h, norm_nonneg x.2]

theorem continuousAt_lift {v : ℂ} (h0 : v ≠ 0) : ContinuousAt lift v := by
  unfold lift
  refine ContinuousAt.prodMk (ContinuousAt.mul ?_ continuousAt_id) continuousAt_id
  refine Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.div ?_ ?_ ?_)
  · apply Continuous.continuousAt; fun_prop
  · apply Continuous.continuousAt; fun_prop
  · exact norm_ne_zero_iff.mpr h0

/-! ### The zero of the slice function -/

theorem exists_rho : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 2 + r ^ 3 = 1 := by
  have hc : ContinuousOn (fun r : ℝ => r ^ 2 + r ^ 3) (Icc 0 1) := by
    apply Continuous.continuousOn; fun_prop
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc
    (show (1 : ℝ) ∈ Icc _ _ by constructor <;> norm_num)
  change r ^ 2 + r ^ 3 = 1 at h
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_, h⟩
  · rintro rfl; norm_num at h
  · rintro rfl; norm_num at h

/-- The norm of the second coordinate on the knot. -/
def rho : ℝ := exists_rho.choose
theorem rho_pos : 0 < rho := exists_rho.choose_spec.1
theorem rho_lt : rho < 1 := exists_rho.choose_spec.2.1
theorem rho_eq : rho ^ 2 + rho ^ 3 = 1 := exists_rho.choose_spec.2.2

theorem rho_unique {r : ℝ} (hr : 0 ≤ r) (h : r ^ 2 + r ^ 3 = 1) : r = rho := by
  have h1 := rho_pos
  have h2 := rho_eq
  rcases lt_trichotomy r rho with h3 | h3 | h3
  · have h4 := pow_lt_pow_left₀ h3 hr (two_ne_zero)
    have h5 := pow_lt_pow_left₀ h3 hr (three_ne_zero)
    linarith
  · exact h3
  · have h4 := pow_lt_pow_left₀ h3 h1.le (two_ne_zero)
    have h5 := pow_lt_pow_left₀ h3 h1.le (three_ne_zero)
    linarith

theorem slicePoly_eq {v : ℂ} (h0 : v ≠ 0) :
    slicePoly v = v ^ 2 * (((1 - ‖v‖ ^ 2) / ‖v‖ ^ 2 : ℝ) + v) := by
  have h2 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have h4 : conj v ≠ 0 := (map_ne_zero _).mpr h0
  have h5 := Complex.conj_mul' v
  unfold slicePoly
  push_cast
  rw [← h5]
  field_simp

theorem slicePoly_rho : slicePoly (-rho) = 0 := by
  have h1 := rho_pos
  have h2 := rho_eq
  rw [slicePoly_eq (by exact_mod_cast (neg_ne_zero.mpr h1.ne'))]
  have h3 : ‖(-rho : ℂ)‖ = rho := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h1.le]
  have h4 : (1 - rho ^ 2) / rho ^ 2 = rho := by
    rw [div_eq_iff (by positivity)]; linarith
  rw [h3, h4]
  ring

theorem slicePoly_eq_zero {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ ≤ 1) (h : slicePoly v = 0) :
    v = -rho := by
  rw [slicePoly_eq h0] at h
  have h2 : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have h3 : v = -(((1 - ‖v‖ ^ 2) / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rcases mul_eq_zero.mp h with h4 | h4
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h4) h0
    · exact eq_neg_of_add_eq_zero_right h4
  have h4 : 0 ≤ (1 - ‖v‖ ^ 2) / ‖v‖ ^ 2 := div_nonneg (by nlinarith) (by positivity)
  have h5 : ‖v‖ = (1 - ‖v‖ ^ 2) / ‖v‖ ^ 2 := by
    conv_lhs => rw [h3]
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h4]
  have h6 : ‖v‖ = rho := by
    refine rho_unique h2.le ?_
    rw [eq_div_iff (by positivity)] at h5
    linarith
  rw [h3, ← h5, h6]

/-- The derivative of the slice function at its zero. -/
def sliceDeriv : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (Complex.reCLM.smulRight ((2 * rho + 3 * rho ^ 2 : ℝ) : ℂ) +
      Complex.imCLM.smulRight (((rho ^ 2 : ℝ) : ℂ) * I))
    (Complex.reCLM.smulRight (((2 * rho + 3 * rho ^ 2)⁻¹ : ℝ) : ℂ) +
      Complex.imCLM.smulRight (((rho ^ 2)⁻¹ : ℝ) * I))
    (by
      have h1 := rho_pos
      have h2 : 2 * rho + 3 * rho ^ 2 ≠ 0 := by positivity
      have h3 : rho ^ 2 ≠ 0 := by positivity
      refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_
      · simp [-Complex.ofReal_add, -Complex.ofReal_mul, -Complex.ofReal_pow, h2]
      · simp [-Complex.ofReal_add, -Complex.ofReal_mul, -Complex.ofReal_pow, h3])
    (by
      have h1 := rho_pos
      have h2 : 2 * rho + 3 * rho ^ 2 ≠ 0 := by positivity
      have h3 : rho ^ 2 ≠ 0 := by positivity
      refine ContinuousLinearMap.ext fun z => Complex.ext ?_ ?_
      · simp [-Complex.ofReal_add, -Complex.ofReal_mul, -Complex.ofReal_pow, h2]
      · simp [-Complex.ofReal_add, -Complex.ofReal_mul, -Complex.ofReal_pow, h3])

theorem hasStrictFDerivAt_slicePoly :
    HasStrictFDerivAt slicePoly (sliceDeriv : ℂ →L[ℝ] ℂ) (-rho : ℂ) := by
  have h1 := rho_pos
  have hr : (rho : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have hid : HasStrictFDerivAt (fun v : ℂ => v) (ContinuousLinearMap.id ℝ ℂ) (-rho : ℂ) :=
    hasStrictFDerivAt_id _
  have hconj : HasStrictFDerivAt (fun v : ℂ => conj v) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (-rho : ℂ) := Complex.conjCLE.hasStrictFDerivAt
  have hc0 : conj (-rho : ℂ) = -rho := by simp
  have hinv := (hasStrictDerivAt_inv (x := conj (-rho : ℂ)) (by rw [hc0]; exact neg_ne_zero.mpr hr)
    ).comp_hasStrictFDerivAt (-rho : ℂ) hconj
  have h := ((hid.mul hinv).sub (hid.pow 2)).add (hid.pow 3)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
  have h2 : (rho : ℂ) ^ 2 + (rho : ℂ) ^ 3 = 1 := by exact_mod_cast rho_eq
  have h3 : (rho : ℂ)⁻¹ = rho + (rho : ℂ) ^ 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination h2)
  have hz : z = z.re + z.im * I := (Complex.re_add_im z).symm
  have hz' : conj z = z.re - z.im * I := Complex.ext (by simp) (by simp)
  change -(rho : ℂ) * (-((conj (-rho : ℂ)) ^ 2)⁻¹ * conj z) + (conj (-rho : ℂ))⁻¹ * z -
      (2 • (-rho : ℂ) ^ (2 - 1)) * z + (3 • (-rho : ℂ) ^ (3 - 1)) * z =
    (z.re : ℂ) * ((2 * rho + 3 * rho ^ 2 : ℝ) : ℂ) + (z.im : ℂ) * (((rho ^ 2 : ℝ) : ℂ) * I)
  have h4 : -(rho : ℂ) * (-((conj (-rho : ℂ)) ^ 2)⁻¹ * conj z) = (rho : ℂ)⁻¹ * conj z := by
    rw [hc0]; field_simp
  rw [h4, hc0, inv_neg, h3, hz']
  simp only [nsmul_eq_mul]
  push_cast
  norm_num
  linear_combination (-(rho : ℂ) - rho ^ 2 + 2 * rho + 3 * rho ^ 2) * hz

theorem contDiffAt_slicePoly {v : ℂ} (hv : v ≠ 0) : ContDiffAt ℝ ∞ slicePoly v := by
  have hc : ContDiffAt ℝ ∞ (fun v : ℂ => conj v) v := Complex.conjCLE.contDiff.contDiffAt
  have hid : ContDiffAt ℝ ∞ (fun v : ℂ => v) v := contDiffAt_id
  exact ((hid.mul (hc.inv ((map_ne_zero _).mpr hv))).sub (hid.pow 2)).add (hid.pow 3)

/-- For small `ε` the slice function has a smooth inverse on `{|w| ≤ ε}`. -/
theorem exists_slice_inverse : ∃ (ε : ℝ) (s : ℂ → ℂ), 0 < ε ∧ ε < 1 ∧
    (∀ w ∈ closedBall (0 : ℂ) ε, ContDiffAt ℝ ∞ s w) ∧
    (∀ w ∈ closedBall (0 : ℂ) ε, s w ≠ 0 ∧ ‖s w‖ < 1 ∧ slicePoly (s w) = w) ∧
    ∀ v : ℂ, v ≠ 0 → ‖v‖ < 1 → slicePoly v ∈ closedBall (0 : ℂ) ε → s (slicePoly v) = v := by
  let e := hasStrictFDerivAt_slicePoly.toOpenPartialHomeomorph slicePoly
  have he : ∀ v, e v = slicePoly v := fun v => rfl
  have hsrc : (-rho : ℂ) ∈ e.source :=
    hasStrictFDerivAt_slicePoly.mem_toOpenPartialHomeomorph_source
  have htar : (0 : ℂ) ∈ e.target := by
    have h := e.map_source hsrc
    rwa [he, slicePoly_rho] at h
  have hinv0 : e.symm 0 = -rho := by
    have h := e.left_inv hsrc
    rwa [he, slicePoly_rho] at h
  let A : Set ℂ := {v | v ≠ 0 ∧ ‖v‖ < 1}
  have hA : IsOpen A := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hrA : (-rho : ℂ) ∈ A := by
    refine ⟨neg_ne_zero.mpr (by exact_mod_cast rho_pos.ne'), ?_⟩
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
    exact rho_lt
  let D : Set ℂ := {v | fderiv ℝ slicePoly v ∈ range ((↑) : (ℂ ≃L[ℝ] ℂ) → ℂ →L[ℝ] ℂ)}
  have hD : D ∈ 𝓝 (-rho : ℂ) := by
    have h1 : ContDiffOn ℝ ∞ slicePoly {v | v ≠ 0} := fun v hv =>
      (contDiffAt_slicePoly hv).contDiffWithinAt
    have h2 : ContinuousAt (fderiv ℝ slicePoly) (-rho : ℂ) :=
      (h1.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).continuousAt
        (isOpen_ne.mem_nhds hrA.1)
    refine h2.preimage_mem_nhds ?_
    rw [hasStrictFDerivAt_slicePoly.hasFDerivAt.fderiv]
    exact sliceDeriv.nhds
  have hnear : e.target ∩ e.symm ⁻¹' (A ∩ D) ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem (e.open_target.mem_nhds htar) ?_
    exact (e.continuousAt_symm htar).preimage_mem_nhds
      (by rw [hinv0]; exact inter_mem (hA.mem_nhds hrA) hD)
  obtain ⟨ε₁, hε₁, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  let B : Set ℂ := (closedBall 0 1 \ ball 0 (1 / 2)) \ e.source
  have hB : IsCompact B :=
    ((isCompact_closedBall 0 1).diff isOpen_ball).diff e.open_source
  have hB0 : ∀ v ∈ B, v ≠ 0 := by
    rintro v ⟨⟨-, hv⟩, -⟩ rfl
    exact hv (by simp)
  have hBc : ContinuousOn slicePoly B := by
    unfold slicePoly
    refine ((continuousOn_id.mul (Complex.continuous_conj.continuousOn.inv₀ fun v hv => ?_)).sub
      (by fun_prop)).add (by fun_prop)
    exact (map_ne_zero _).mpr (hB0 v hv)
  obtain ⟨δ, hδ, hBδ⟩ : ∃ δ > 0, ∀ v ∈ B, δ ≤ ‖slicePoly v‖ := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨v, hv, hmin⟩ := hB.exists_isMinOn h hBc.norm
      refine ⟨‖slicePoly v‖, norm_pos_iff.mpr fun h0 => ?_, fun v' hv' => hmin hv'⟩
      have h1 := slicePoly_eq_zero (hB0 v hv) (by simpa using hv.1.1) h0
      exact hv.2 (h1 ▸ hsrc)
  have hε : 0 < min ε₁ (min (δ / 2) (1 / 2)) := by positivity
  have hle1 : min ε₁ (min (δ / 2) (1 / 2)) ≤ ε₁ := min_le_left _ _
  have hle2 : min ε₁ (min (δ / 2) (1 / 2)) ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hle3 : min ε₁ (min (δ / 2) (1 / 2)) ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min ε₁ (min (δ / 2) (1 / 2)), e.symm, hε, by linarith, ?_, ?_, ?_⟩
  · intro w hw
    have h := hball (closedBall_subset_closedBall hle1 hw)
    obtain ⟨L, hL⟩ := h.2.2
    have h1 := contDiffAt_slicePoly h.2.1.1
    refine e.contDiffAt_symm (f₀' := L) h.1 ?_ h1
    rw [hL]
    exact (h1.differentiableAt (by simp)).hasFDerivAt
  · intro w hw
    have h := hball (closedBall_subset_closedBall hle1 hw)
    exact ⟨h.2.1.1, h.2.1.2, e.right_inv h.1⟩
  · intro v h0 h1 hv
    rw [mem_closedBall_zero_iff] at hv
    refine e.left_inv ?_
    by_contra hs
    by_cases h2 : ‖v‖ < 1 / 2
    · have h3 : ‖v * (conj v)⁻¹‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_conj, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0)]
      have h4 : v * (conj v)⁻¹ = slicePoly v + v ^ 2 - v ^ 3 := by unfold slicePoly; ring
      have h5 : ‖slicePoly v + v ^ 2 - v ^ 3‖ ≤ ‖slicePoly v‖ + ‖v‖ ^ 2 + ‖v‖ ^ 3 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow]
      have h6 : ‖v‖ ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
      have h7 : ‖v‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      rw [← h4, h3] at h5
      norm_num at h6 h7
      linarith
    · have h3 := hBδ v ⟨⟨by simpa using h1.le, by simpa using h2⟩, hs⟩
      linarith

/-! ### The tube around the knot -/

/-- An admissible radius of the tube. -/
def tubeRadius : ℝ := exists_slice_inverse.choose

/-- The coordinate `v` of the slice as a function of `f`. -/
def sliceInv : ℂ → ℂ := exists_slice_inverse.choose_spec.choose

theorem tubeRadius_pos : 0 < tubeRadius := exists_slice_inverse.choose_spec.choose_spec.1

theorem tubeRadius_lt : tubeRadius < 1 := exists_slice_inverse.choose_spec.choose_spec.2.1

theorem contDiffAt_sliceInv {w : ℂ} (hw : ‖w‖ ≤ tubeRadius) : ContDiffAt ℝ ∞ sliceInv w :=
  exists_slice_inverse.choose_spec.choose_spec.2.2.1 w (mem_closedBall_zero_iff.mpr hw)

theorem continuousOn_sliceInv : ContinuousOn sliceInv (closedBall 0 tubeRadius) := fun _ hw =>
  (contDiffAt_sliceInv (mem_closedBall_zero_iff.mp hw)).continuousAt.continuousWithinAt

theorem sliceInv_spec {w : ℂ} (hw : ‖w‖ ≤ tubeRadius) :
    sliceInv w ≠ 0 ∧ ‖sliceInv w‖ < 1 ∧ slicePoly (sliceInv w) = w :=
  exists_slice_inverse.choose_spec.choose_spec.2.2.2.1 w (mem_closedBall_zero_iff.mpr hw)

theorem sliceInv_slicePoly {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (h : ‖slicePoly v‖ ≤ tubeRadius) :
    sliceInv (slicePoly v) = v :=
  exists_slice_inverse.choose_spec.choose_spec.2.2.2.2 v h0 h1 (mem_closedBall_zero_iff.mpr h)

/-- The closed tube `N = S ∩ {|f| ≤ ε}`. -/
def tube (ε : ℝ) : Set (ℂ × ℂ) := {x | x ∈ threeSphere ∧ ‖poly x‖ ≤ ε}

theorem knot_subset_tube {ε : ℝ} (hε : 0 ≤ ε) : knot ⊆ tube ε := by
  rintro x ⟨h1, h2⟩
  exact ⟨h1, by rw [h2, norm_zero]; exact hε⟩

theorem tube_ne_zero {ε : ℝ} (hε : ε ≤ tubeRadius) {x : ℂ × ℂ} (hx : x ∈ tube ε) :
    x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  have h1 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx.1
  have h2 : ‖x.1 ^ 2 + x.2 ^ 3‖ < 1 := (hx.2.trans hε).trans_lt tubeRadius_lt
  constructor
  · intro h
    rw [h] at h1 h2
    have h3 : ‖x.2‖ = 1 := by
      have h4 : ‖x.2‖ ^ 2 = 1 := by simpa using h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4
    simp [h3] at h2
  · intro h
    rw [h] at h1 h2
    have h3 : ‖x.1‖ = 1 := by
      have h4 : ‖x.1‖ ^ 2 = 1 := by simpa using h1
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4
    simp [h3] at h2

/-- The point `(ρ^{3/2}(-1), -ρ)` of the knot with phase one. -/
def knotBase : ℂ × ℂ := lift (-rho)

theorem neg_rho_ne : (-rho : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast rho_pos.ne')

theorem norm_neg_rho : ‖(-rho : ℂ)‖ < 1 := by
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg rho_pos.le]
  exact rho_lt

theorem knotBase_mem : knotBase ∈ knot :=
  ⟨lift_mem neg_rho_ne norm_neg_rho.le, by
    unfold knotBase
    rw [poly_lift neg_rho_ne norm_neg_rho.le, slicePoly_rho]⟩

theorem act_mem_knot {z : ℂ} (hz : ‖z‖ = 1) {x : ℂ × ℂ} (hx : x ∈ knot) : act z x ∈ knot :=
  ⟨(act_mem_threeSphere hz).mpr hx.1, by rw [poly_act, hx.2, mul_zero]⟩

/-- A point is recovered from its phase and its position in the slice. -/
theorem act_phase_lift {x : ℂ × ℂ} (hx : x ∈ threeSphere) (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) :
    act (phase x) (lift ((phase x)⁻¹ ^ 2 * x.2)) = x := by
  have hn := norm_phase h1 h2
  have h0 : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have hn' : ‖(phase x)⁻¹‖ = 1 := by rw [norm_inv, hn, inv_one]
  have h3 : act (phase x)⁻¹ x = lift ((phase x)⁻¹ ^ 2 * x.2) := by
    refine eq_lift ((act_mem_threeSphere hn').mpr hx) ?_ ?_ ?_
    · exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h1
    · exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h2
    · rw [phase_act hn', inv_mul_cancel₀ h0]
  rw [← h3, ← act_mul, mul_inv_cancel₀ h0, act_one]

theorem slicePoly_phase {x : ℂ × ℂ} (hx : x ∈ threeSphere) (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) :
    slicePoly ((phase x)⁻¹ ^ 2 * x.2) = (phase x)⁻¹ ^ 6 * poly x := by
  have hn := norm_phase h1 h2
  have h0 : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h3 : ‖(phase x)⁻¹ ^ 2 * x.2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_inv, hn, inv_one, one_pow, one_mul]
    exact snd_norm_lt hx h1
  have h4 : (phase x)⁻¹ ^ 2 * x.2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h2
  rw [← poly_lift h4 h3.le]
  conv_rhs => rw [← act_phase_lift hx h1 h2, poly_act]
  rw [act_phase_lift hx h1 h2, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]

theorem act_phase_knotBase {x : ℂ × ℂ} (hx : x ∈ knot) : act (phase x) knotBase = x := by
  obtain ⟨h1, h2⟩ := knot_ne_zero hx
  have hn := norm_phase h1 h2
  have h0 : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  have h3 : ‖(phase x)⁻¹ ^ 2 * x.2‖ < 1 := by
    rw [norm_mul, norm_pow, norm_inv, hn, inv_one, one_pow, one_mul]
    exact snd_norm_lt hx.1 h1
  have h4 : (phase x)⁻¹ ^ 2 * x.2 ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h2
  have h5 := slicePoly_eq_zero h4 h3.le (by rw [slicePoly_phase hx.1 h1 h2, hx.2, mul_zero])
  have h6 := act_phase_lift hx.1 h1 h2
  rwa [h5] at h6

theorem phase_knotBase : phase knotBase = 1 := phase_lift neg_rho_ne norm_neg_rho

/-- The trefoil is the torus knot `z ↦ (u₀z³, v₀z²)`, where `(u₀,v₀)` is a point of it. -/
def knotHomeo : Circle ≃ₜ knot where
  toFun z := ⟨act z knotBase, act_mem_knot z.norm_coe knotBase_mem⟩
  invFun x := ⟨phase x, mem_sphere_zero_iff_norm.mpr
    (norm_phase (knot_ne_zero x.2).1 (knot_ne_zero x.2).2)⟩
  left_inv z := by
    apply Circle.ext
    change phase (act z knotBase) = z
    rw [phase_act z.norm_coe, phase_knotBase, mul_one]
  right_inv x := Subtype.ext (act_phase_knotBase x.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x => ?_) _
    exact (continuousAt_phase (knot_ne_zero x.2).1 (knot_ne_zero x.2).2).comp
      continuousAt_subtypeVal

theorem norm_twist {k : ℂ × ℂ} (hk : k ∈ knot) (w : ℂ) : ‖(phase k)⁻¹ ^ 6 * w‖ = ‖w‖ := by
  rw [norm_mul, norm_pow, norm_inv, norm_phase (knot_ne_zero hk).1 (knot_ne_zero hk).2]
  simp

/-- The point of the tube over the point `k` of the knot with the value `w` of `f`. -/
def tubePoint (k : ℂ × ℂ) (w : ℂ) : ℂ × ℂ :=
  act (phase k) (lift (sliceInv ((phase k)⁻¹ ^ 6 * w)))

theorem poly_tubePoint {k : ℂ × ℂ} (hk : k ∈ knot) {w : ℂ} (hw : ‖w‖ ≤ tubeRadius) :
    poly (tubePoint k w) = w := by
  have hn := norm_phase (knot_ne_zero hk).1 (knot_ne_zero hk).2
  have h0 : phase k ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  obtain ⟨h1, h2, h3⟩ := sliceInv_spec (by rwa [norm_twist hk w] : ‖(phase k)⁻¹ ^ 6 * w‖ ≤ _)
  unfold tubePoint
  rw [poly_act, poly_lift h1 h2.le, h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow,
    one_mul]

theorem tubePoint_mem {k : ℂ × ℂ} (hk : k ∈ knot) {w : ℂ} (hw : ‖w‖ ≤ tubeRadius) :
    tubePoint k w ∈ threeSphere := by
  have hn := norm_phase (knot_ne_zero hk).1 (knot_ne_zero hk).2
  obtain ⟨h1, h2, -⟩ := sliceInv_spec (by rwa [norm_twist hk w] : ‖(phase k)⁻¹ ^ 6 * w‖ ≤ _)
  exact (act_mem_threeSphere hn).mpr (lift_mem h1 h2.le)

theorem phase_tubePoint {k : ℂ × ℂ} (hk : k ∈ knot) {w : ℂ} (hw : ‖w‖ ≤ tubeRadius) :
    phase (tubePoint k w) = phase k := by
  have hn := norm_phase (knot_ne_zero hk).1 (knot_ne_zero hk).2
  obtain ⟨h1, h2, -⟩ := sliceInv_spec (by rwa [norm_twist hk w] : ‖(phase k)⁻¹ ^ 6 * w‖ ≤ _)
  unfold tubePoint
  rw [phase_act hn, phase_lift h1 h2, mul_one]

/-- For `ε ≤ tubeRadius` the set `N = S ∩ {|f| ≤ ε}` is the product of the knot and a closed
disc, and the second coordinate is `f`. -/
def tubeHomeo {ε : ℝ} (hε : ε ≤ tubeRadius) : tube ε ≃ₜ knot × closedBall (0 : ℂ) ε where
  toFun x := (⟨act (phase x) knotBase, act_mem_knot
      (norm_phase (tube_ne_zero hε x.2).1 (tube_ne_zero hε x.2).2) knotBase_mem⟩,
    ⟨poly x, mem_closedBall_zero_iff.mpr x.2.2⟩)
  invFun q := ⟨tubePoint q.1 q.2, tubePoint_mem q.1.2
      ((mem_closedBall_zero_iff.mp q.2.2).trans hε), by
    rw [poly_tubePoint q.1.2 ((mem_closedBall_zero_iff.mp q.2.2).trans hε)]
    exact mem_closedBall_zero_iff.mp q.2.2⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := tube_ne_zero hε x.2
    have hn := norm_phase h1 h2
    have h0 : phase (x : ℂ × ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
    ext1
    change tubePoint (act (phase x) knotBase) (poly x) = x
    unfold tubePoint
    rw [phase_act hn, phase_knotBase, mul_one, ← slicePoly_phase x.2.1 h1 h2,
      sliceInv_slicePoly, act_phase_lift x.2.1 h1 h2]
    · exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h2
    · rw [norm_mul, norm_pow, norm_inv, hn, inv_one, one_pow, one_mul]
      exact snd_norm_lt x.2.1 h1
    · rw [slicePoly_phase x.2.1 h1 h2, norm_mul, norm_pow, norm_inv, hn, inv_one, one_pow,
        one_mul]
      exact x.2.2.trans hε
  right_inv q := by
    have hw := (mem_closedBall_zero_iff.mp q.2.2).trans hε
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (poly_tubePoint q.1.2 hw))
    change act (phase (tubePoint q.1 q.2)) knotBase = q.1
    rw [phase_tubePoint q.1.2 hw, act_phase_knotBase q.1.2]
  continuous_toFun := by
    have h : Continuous fun x : tube ε => phase x := continuous_iff_continuousAt.mpr fun x =>
      (continuousAt_phase (tube_ne_zero hε x.2).1 (tube_ne_zero hε x.2).2).comp
        continuousAt_subtypeVal
    exact ((continuous_act.comp (h.prodMk continuous_const)).subtype_mk _).prodMk
      ((continuous_poly.comp continuous_subtypeVal).subtype_mk _)
  continuous_invFun := by
    have h : Continuous fun q : knot × closedBall (0 : ℂ) ε => phase q.1 :=
      continuous_iff_continuousAt.mpr fun q =>
        ContinuousAt.comp (f := fun q : knot × closedBall (0 : ℂ) ε => (q.1 : ℂ × ℂ))
          (continuousAt_phase (knot_ne_zero q.1.2).1 (knot_ne_zero q.1.2).2) (by fun_prop)
    have h0 : ∀ q : knot × closedBall (0 : ℂ) ε, phase q.1 ≠ 0 := fun q =>
      norm_ne_zero_iff.mp (by
        rw [norm_phase (knot_ne_zero q.1.2).1 (knot_ne_zero q.1.2).2]; exact one_ne_zero)
    have hw : ∀ q : knot × closedBall (0 : ℂ) ε,
        ‖(phase q.1)⁻¹ ^ 6 * (q.2 : ℂ)‖ ≤ tubeRadius := fun q => by
      rw [norm_twist q.1.2]
      exact (mem_closedBall_zero_iff.mp q.2.2).trans hε
    have h1 : Continuous fun q : knot × closedBall (0 : ℂ) ε =>
        sliceInv ((phase q.1)⁻¹ ^ 6 * (q.2 : ℂ)) :=
      continuousOn_sliceInv.comp_continuous (((h.inv₀ h0).pow 6).mul (by fun_prop)) fun q =>
        mem_closedBall_zero_iff.mpr (hw q)
    have h2 : Continuous fun q : knot × closedBall (0 : ℂ) ε =>
        lift (sliceInv ((phase q.1)⁻¹ ^ 6 * (q.2 : ℂ))) :=
      continuous_iff_continuousAt.mpr fun q =>
        ContinuousAt.comp (g := lift) (continuousAt_lift (sliceInv_spec (hw q)).1) h1.continuousAt
    exact (continuous_act.comp (h.prodMk h2)).subtype_mk _

/-- The second coordinate of the tube is `f`. -/
theorem tubeHomeo_snd {ε : ℝ} (hε : ε ≤ tubeRadius) (x : tube ε) :
    ((tubeHomeo hε x).2 : ℂ) = poly x := rfl

/-- On the knot the first coordinate is the identity. -/
theorem tubeHomeo_fst_of_mem_knot {ε : ℝ} (hε : ε ≤ tubeRadius) (x : tube ε)
    (hx : (x : ℂ × ℂ) ∈ knot) : ((tubeHomeo hε x).1 : ℂ × ℂ) = x :=
  act_phase_knotBase hx

/-- The flow acts on the tube as the flow on the knot times the rotation of the disc. -/
theorem tubeHomeo_flow {ε : ℝ} (hε : ε ≤ tubeRadius) (t : ℝ) (x : tube ε) :
    let y : tube ε := ⟨flow t x, flow_mem_threeSphere.mpr x.2.1,
      (norm_poly_flow t x).le.trans x.2.2⟩
    ((tubeHomeo hε y).1 : ℂ × ℂ) = flow t (tubeHomeo hε x).1 ∧
      ((tubeHomeo hε y).2 : ℂ) = Complex.exp (t * I) * (tubeHomeo hε x).2 := by
  refine ⟨?_, poly_flow t x⟩
  change act (phase (flow t x)) knotBase = flow t (act (phase x) knotBase)
  rw [flow_eq_act, flow_eq_act, phase_act (Complex.norm_exp_ofReal_mul_I _), act_mul]

end Trefoil
end Elastic
