-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### The sphere, the polynomial and the flow -/

/-- `f(u,v) = u² + v³`. -/
def poly (x : ℂ × ℂ) : ℂ := x.1 ^ 2 + x.2 ^ 3

/-- The trefoil knot `S ∩ {f = 0}`. -/
def knot : Set (ℂ × ℂ) := {x | x ∈ threeSphere ∧ poly x = 0}

/-- The flow `(u,v) ↦ (e^{it/2} u, e^{it/3} v)`. -/
def flow (t : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp ((t / 2 : ℝ) * I) * x.1, Complex.exp ((t / 3 : ℝ) * I) * x.2)

/-- The return map `(u,v) ↦ (-u, e^{2πi/3} v)`. -/
def monodromy (x : ℂ × ℂ) : ℂ × ℂ :=
  (-x.1, Complex.exp ((2 * Real.pi / 3 : ℝ) * I) * x.2)

@[fun_prop]
theorem continuous_poly : Continuous poly := by unfold poly; fun_prop

@[fun_prop]
theorem continuous_flow : Continuous fun q : ℝ × (ℂ × ℂ) => flow q.1 q.2 := by
  unfold flow; fun_prop

@[fun_prop]
theorem continuous_flow_comp {X : Type*} [TopologicalSpace X] {t : X → ℝ} {g : X → ℂ × ℂ}
    (ht : Continuous t) (hg : Continuous g) : Continuous fun a => flow (t a) (g a) :=
  continuous_flow.comp (ht.prodMk hg)

@[simp] theorem flow_zero (x : ℂ × ℂ) : flow 0 x = x := by simp [flow]

theorem flow_add (s t : ℝ) (x : ℂ × ℂ) : flow (s + t) x = flow s (flow t x) := by
  unfold flow
  ext1
  · simp only [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

@[simp] theorem flow_neg_flow (t : ℝ) (x : ℂ × ℂ) : flow (-t) (flow t x) = x := by
  rw [← flow_add, neg_add_cancel, flow_zero]

@[simp] theorem flow_flow_neg (t : ℝ) (x : ℂ × ℂ) : flow t (flow (-t) x) = x := by
  rw [← flow_add, add_neg_cancel, flow_zero]

/-- The flow multiplies `f` by `e^{it}`. -/
theorem poly_flow (t : ℝ) (x : ℂ × ℂ) : poly (flow t x) = Complex.exp (t * I) * poly x := by
  unfold poly flow
  simp only [mul_pow, ← Complex.exp_natCast_mul]
  rw [mul_add]
  congr 3 <;> (push_cast; ring_nf)

theorem norm_poly_flow (t : ℝ) (x : ℂ × ℂ) : ‖poly (flow t x)‖ = ‖poly x‖ := by
  rw [poly_flow, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The flow preserves the sphere. -/
theorem flow_mem_threeSphere {t : ℝ} {x : ℂ × ℂ} :
    flow t x ∈ threeSphere ↔ x ∈ threeSphere := by
  simp only [threeSphere, flow, mem_ofPred_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem poly_flow_eq_zero {t : ℝ} {x : ℂ × ℂ} : poly (flow t x) = 0 ↔ poly x = 0 := by
  rw [← norm_eq_zero, norm_poly_flow, norm_eq_zero]

/-- The flow preserves the knot. -/
theorem flow_mem_knot {t : ℝ} {x : ℂ × ℂ} : flow t x ∈ knot ↔ x ∈ knot := by
  simp only [knot, mem_ofPred_eq, flow_mem_threeSphere, poly_flow_eq_zero]

/-- The time-`2π` map is the return map. -/
theorem flow_two_pi (x : ℂ × ℂ) : flow (2 * Real.pi) x = monodromy x := by
  unfold flow monodromy
  have h : ((2 * Real.pi / 2 : ℝ) : ℂ) * I = Real.pi * I := by
    congr 2; ring
  rw [h, Complex.exp_pi_mul_I, neg_one_mul]

theorem monodromy_iterate (n : ℕ) (x : ℂ × ℂ) :
    monodromy^[n] x = flow (2 * Real.pi * n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← flow_two_pi, ← flow_add]
    congr 1; push_cast; ring

/-- The return map has order six. -/
theorem monodromy_iterate_six (x : ℂ × ℂ) : monodromy^[6] x = x := by
  rw [monodromy_iterate]
  unfold flow
  have h1 : (((2 * Real.pi * (6 : ℕ)) / 2 : ℝ) : ℂ) * I = (3 : ℕ) * (2 * Real.pi * I) := by
    push_cast; ring
  have h2 : (((2 * Real.pi * (6 : ℕ)) / 3 : ℝ) : ℂ) * I = (2 : ℕ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_natCast_mul, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I]
  simp

/-- The flow as a one-parameter group of homeomorphisms. -/
def flowHomeo (t : ℝ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun := flow t
  invFun := flow (-t)
  left_inv := flow_neg_flow t
  right_inv := flow_flow_neg t
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-! ### Regions of the complement and their fibres

For `J ⊆ ℝ` let `region J` be the part of `S ∖ K` where `|f| ∈ J`. So `region univ` is the
complement of the knot, `region (Ici ε)` is the exterior `X` of the open tube `{|f| < ε}`, and
`region {ε}` is the boundary of the tube. The set `fibre J` is the part where `f` is positive. -/

def region (J : Set ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ threeSphere ∧ poly x ≠ 0 ∧ ‖poly x‖ ∈ J}

def fibre (J : Set ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ threeSphere ∧ 0 < (poly x).re ∧ (poly x).im = 0 ∧ ‖poly x‖ ∈ J}

theorem region_univ : region univ = threeSphere \ knot := by
  ext x
  simp only [region, knot, mem_ofPred_eq, mem_univ, and_true, Set.mem_sdiff]
  tauto

theorem region_Ici {ε : ℝ} (hε : 0 < ε) :
    region (Ici ε) = threeSphere \ {x | ‖poly x‖ < ε} := by
  ext x
  simp only [region, mem_ofPred_eq, mem_Ici, Set.mem_sdiff, not_lt]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  exact norm_pos_iff.mp (hε.trans_le h.2)

theorem mem_fibre_iff {J : Set ℝ} {x : ℂ × ℂ} :
    x ∈ fibre J ↔ x ∈ region J ∧ poly x = (‖poly x‖ : ℂ) := by
  simp only [fibre, region, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h : poly x = ((poly x).re : ℂ) := by
      apply Complex.ext <;> simp [h3]
    refine ⟨⟨h1, fun h0 => ?_, h4⟩, ?_⟩
    · rw [h0] at h2; simp at h2
    · conv_rhs => rw [h, Complex.norm_real, Real.norm_of_nonneg h2.le]
      exact h
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨h1, ?_, ?_, h3⟩
    · rw [h4, Complex.ofReal_re]; exact norm_pos_iff.mpr h2
    · rw [h4, Complex.ofReal_im]

theorem fibre_subset_region (J : Set ℝ) : fibre J ⊆ region J :=
  fun _ hx => (mem_fibre_iff.mp hx).1

theorem fibre_eq_inter (J : Set ℝ) : fibre J = region J ∩ fibre univ := by
  ext x
  simp only [fibre, region, mem_inter_iff, mem_ofPred_eq, mem_univ, and_true]
  refine ⟨fun h => ⟨⟨h.1, fun h0 => ?_, h.2.2.2⟩, h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨h.1.1, h.2.2.1, h.2.2.2, h.1.2.2⟩⟩
  have := h.2.1; rw [h0] at this; simp at this

theorem flow_mem_region {J : Set ℝ} {t : ℝ} {x : ℂ × ℂ} :
    flow t x ∈ region J ↔ x ∈ region J := by
  simp only [region, mem_ofPred_eq, flow_mem_threeSphere, norm_poly_flow, ne_eq,
    poly_flow_eq_zero]

/-- The return map preserves each fibre. -/
theorem monodromy_mem_fibre {J : Set ℝ} {x : ℂ × ℂ} :
    monodromy x ∈ fibre J ↔ x ∈ fibre J := by
  have hp : poly (monodromy x) = poly x := by
    rw [← flow_two_pi, poly_flow]
    push_cast
    rw [Complex.exp_two_pi_mul_I, one_mul]
  rw [mem_fibre_iff, mem_fibre_iff, hp, ← flow_two_pi, flow_mem_region]

/-! ### The angular pullback -/

/-- Points of `region J` with a real choice `t` of the argument of `f`. -/
def angular (J : Set ℝ) : Set ((ℂ × ℂ) × ℝ) :=
  {p | p.1 ∈ region J ∧ poly p.1 / (‖poly p.1‖ : ℂ) = Complex.exp (p.2 * I)}

theorem flow_neg_mem_fibre {J : Set ℝ} {x : ℂ × ℂ} {t : ℝ} (hp : (x, t) ∈ angular J) :
    flow (-t) x ∈ fibre J := by
  rw [mem_fibre_iff, flow_mem_region]
  refine ⟨hp.1, ?_⟩
  have h0 : (‖poly x‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hp.1.2.1
  have h1 : poly x = Complex.exp (t * I) * ‖poly x‖ := by
    rw [← hp.2, div_mul_cancel₀ _ h0]
  rw [norm_poly_flow, poly_flow]
  nth_rewrite 1 [h1]
  rw [← mul_assoc, ← Complex.exp_add]
  simp

theorem flow_mem_angular {J : Set ℝ} {y : ℂ × ℂ} (hy : y ∈ fibre J) (t : ℝ) :
    (flow t y, t) ∈ angular J := by
  rw [mem_fibre_iff] at hy
  refine ⟨flow_mem_region.mpr hy.1, ?_⟩
  have h0 : (‖poly y‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hy.1.2.1
  change poly (flow t y) / (‖poly (flow t y)‖ : ℂ) = _
  rw [norm_poly_flow, poly_flow, mul_div_assoc, ← hy.2]
  rw [← hy.2] at h0
  rw [div_self h0, mul_one]

/-- The angular pullback is the product of the positive fibre and the line. The map is
`(x,t) ↦ (flow (-t) x, t)`, with inverse `(y,t) ↦ (flow t y, t)`. -/
def angularHomeo (J : Set ℝ) : angular J ≃ₜ fibre J × ℝ where
  toFun p := (⟨flow (-p.1.2) p.1.1, flow_neg_mem_fibre p.2⟩, p.1.2)
  invFun q := ⟨(flow q.2 q.1, q.2), flow_mem_angular q.1.2 q.2⟩
  left_inv p := by ext1; simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The period `(x,t) ↦ (x,t+2π)` of the angular pullback. -/
theorem angular_shift {J : Set ℝ} {p : (ℂ × ℂ) × ℝ} (n : ℤ) :
    (p.1, p.2 + n * (2 * Real.pi)) ∈ angular J ↔ p ∈ angular J := by
  have h : Complex.exp ((p.2 + n * (2 * Real.pi) : ℝ) * I) = Complex.exp (p.2 * I) := by
    push_cast
    rw [add_mul, mul_assoc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [angular, mem_ofPred_eq, h]

/-- In the product the period is `(R y, t) ↦ (y, t+2π)`, where `R` is the return map. -/
theorem angularHomeo_shift {J : Set ℝ} (p : angular J) :
    let q := angularHomeo J ⟨(p.1.1, p.1.2 + 2 * Real.pi),
      by simpa using (angular_shift (J := J) (p := p.1) 1).mpr p.2⟩
    monodromy q.1 = (angularHomeo J p).1 ∧ q.2 = (angularHomeo J p).2 + 2 * Real.pi := by
  refine ⟨?_, rfl⟩
  change monodromy (flow (-(p.1.2 + 2 * Real.pi)) p.1.1) = flow (-p.1.2) p.1.1
  rw [← flow_two_pi, ← flow_add]
  congr 1; ring

/-! ### Product trivializations over arcs -/

/-- The part of `region J` where the argument of `f` is not `t₀ + π` modulo `2π`. -/
def arc (J : Set ℝ) (t₀ : ℝ) : Set (ℂ × ℂ) :=
  {x | x ∈ region J ∧ Complex.exp (-t₀ * I) * poly x ∈ Complex.slitPlane}

/-- The value of the argument of `f` in `(t₀ - π, t₀ + π]`. -/
def arcAngle (t₀ : ℝ) (x : ℂ × ℂ) : ℝ := t₀ + Complex.arg (Complex.exp (-t₀ * I) * poly x)

theorem mem_angular_arcAngle {J : Set ℝ} (t₀ : ℝ) {x : ℂ × ℂ} (hx : x ∈ region J) :
    (x, arcAngle t₀ x) ∈ angular J := by
  refine ⟨hx, ?_⟩
  have h0 : (‖poly x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx.2.1
  have hn : ‖Complex.exp (-t₀ * I) * poly x‖ = ‖poly x‖ := by
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (-t₀ * I) * poly x)
  rw [hn] at h
  rw [div_eq_iff h0]
  change poly x = Complex.exp ((arcAngle t₀ x : ℝ) * I) * _
  unfold arcAngle
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc, mul_comm (Complex.exp (Complex.arg _ * I)), h,
    ← mul_assoc, ← Complex.exp_add]
  simp

theorem continuousAt_arcAngle {t₀ : ℝ} {x : ℂ × ℂ}
    (hx : Complex.exp (-t₀ * I) * poly x ∈ Complex.slitPlane) :
    ContinuousAt (arcAngle t₀) x := by
  unfold arcAngle
  refine continuousAt_const.add ?_
  exact ContinuousAt.comp (f := fun x => Complex.exp (-t₀ * I) * poly x)
    (Complex.continuousAt_arg hx) (by fun_prop)

theorem arcAngle_flow {J : Set ℝ} {t₀ t : ℝ} {y : ℂ × ℂ} (hy : y ∈ fibre J)
    (ht : t ∈ Ioc (t₀ - Real.pi) (t₀ + Real.pi)) : arcAngle t₀ (flow t y) = t := by
  have hr : 0 < ‖poly y‖ := norm_pos_iff.mpr (fibre_subset_region J hy).2.1
  have h : Complex.exp (-t₀ * I) * poly (flow t y) =
      (‖poly y‖ : ℂ) * (Complex.cos (t - t₀ : ℝ) + Complex.sin (t - t₀ : ℝ) * I) := by
    rw [← Complex.exp_mul_I, poly_flow, ← mul_assoc, ← Complex.exp_add, mul_comm,
      ← (mem_fibre_iff.mp hy).2]
    congr 2; push_cast; ring
  unfold arcAngle
  rw [h, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  ring

theorem arcAngle_mem {J : Set ℝ} {t₀ : ℝ} {x : ℂ × ℂ} (hx : x ∈ arc J t₀) :
    arcAngle t₀ x ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi) := by
  have h1 := Complex.neg_pi_lt_arg (Complex.exp (-t₀ * I) * poly x)
  have h2 := lt_of_le_of_ne (Complex.arg_le_pi (Complex.exp (-t₀ * I) * poly x))
    (Complex.mem_slitPlane_iff_arg.mp hx.2).1
  unfold arcAngle
  constructor <;> linarith

theorem flow_mem_arc {J : Set ℝ} {t₀ t : ℝ} {y : ℂ × ℂ} (hy : y ∈ fibre J)
    (ht : t ∈ Ioo (t₀ - Real.pi) (t₀ + Real.pi)) : flow t y ∈ arc J t₀ := by
  have hx : flow t y ∈ region J := flow_mem_region.mpr (fibre_subset_region J hy)
  refine ⟨hx, Complex.mem_slitPlane_iff_arg.mpr ⟨fun h => ?_, ?_⟩⟩
  · have := arcAngle_flow hy ⟨ht.1, ht.2.le⟩
    unfold arcAngle at this
    rw [h] at this
    linarith [ht.2]
  · exact mul_ne_zero (Complex.exp_ne_zero _) hx.2.1

/-- Over an open arc of length `2π` the complement is a product. The map is
`x ↦ (flow (-θ(x)) x, θ(x))`, where `θ(x)` is the argument of `f(x)`, and its inverse is
`(y,t) ↦ flow t y`. -/
def arcHomeo (J : Set ℝ) (t₀ : ℝ) :
    arc J t₀ ≃ₜ fibre J × Ioo (t₀ - Real.pi) (t₀ + Real.pi) where
  toFun x := (⟨flow (-arcAngle t₀ x) x, flow_neg_mem_fibre (mem_angular_arcAngle t₀ x.2.1)⟩,
    ⟨arcAngle t₀ x, arcAngle_mem x.2⟩)
  invFun q := ⟨flow q.2 q.1, flow_mem_arc q.1.2 q.2.2⟩
  left_inv x := by ext1; simp
  right_inv q := by
    have h := arcAngle_flow q.1.2 ⟨q.2.2.1, q.2.2.2.le⟩
    ext1
    · ext1; simp [h]
    · ext1; exact h
  continuous_toFun := by
    have h : Continuous fun x : arc J t₀ => arcAngle t₀ x :=
      continuous_iff_continuousAt.mpr fun x =>
        (continuousAt_arcAngle x.2.2).comp continuousAt_subtypeVal
    exact ((continuous_flow_comp h.neg continuous_subtypeVal).subtype_mk _).prodMk
      (h.subtype_mk _)
  continuous_invFun := by fun_prop

/-! ### The infinite cyclic covering -/

/-- The map `(y,t) ↦ flow t y` from fibre times line onto `region J`. -/
def cover (J : Set ℝ) : C(fibre J × ℝ, region J) where
  toFun q := ⟨flow q.2 q.1, flow_mem_region.mpr (fibre_subset_region J q.1.2)⟩
  continuous_toFun := by fun_prop

/-- Under the product structure of the angular pullback the covering is the projection. -/
theorem cover_angularHomeo {J : Set ℝ} (p : angular J) :
    (cover J (angularHomeo J p) : ℂ × ℂ) = p.1.1 := by
  change flow p.1.2 (flow (-p.1.2) p.1.1) = _
  simp

theorem flow_int_mem_fibre {J : Set ℝ} (n : ℤ) {x : ℂ × ℂ} :
    flow (n * (2 * Real.pi)) x ∈ fibre J ↔ x ∈ fibre J := by
  have hp : poly (flow (n * (2 * Real.pi)) x) = poly x := by
    rw [poly_flow]
    push_cast
    rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [mem_fibre_iff, mem_fibre_iff, hp, flow_mem_region]

/-- Deck transformations: `n` acts by `(y,t) ↦ (R⁻ⁿ y, t + 2πn)`, where `R⁻ⁿ` is the flow at
time `-2πn`. -/
@[reducible] def deckAction (J : Set ℝ) : AddAction ℤ (fibre J × ℝ) where
  vadd n q := (⟨flow ((-n : ℤ) * (2 * Real.pi)) q.1, (flow_int_mem_fibre (-n)).mpr q.1.2⟩,
    q.2 + n * (2 * Real.pi))
  zero_vadd q := by
    ext1
    · ext1; change flow ((-0 : ℤ) * (2 * Real.pi)) q.1 = q.1; simp
    · change q.2 + (0 : ℤ) * (2 * Real.pi) = q.2; simp
  add_vadd m n q := by
    ext1
    · ext1
      change flow ((-(m + n) : ℤ) * (2 * Real.pi)) q.1 =
        flow ((-m : ℤ) * (2 * Real.pi)) (flow ((-n : ℤ) * (2 * Real.pi)) q.1)
      rw [← flow_add]; congr 1; push_cast; ring
    · change q.2 + (m + n : ℤ) * (2 * Real.pi) =
        q.2 + n * (2 * Real.pi) + m * (2 * Real.pi)
      push_cast; ring

/-- Two points have the same image if and only if they differ by a deck transformation. -/
theorem cover_eq_iff {J : Set ℝ} {q q' : fibre J × ℝ} :
    cover J q = cover J q' ↔ ∃ n : ℤ,
      (q.1 : ℂ × ℂ) = flow ((-n : ℤ) * (2 * Real.pi)) q'.1 ∧ q.2 = q'.2 + n * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : flow q.2 q.1 = flow q'.2 q'.1 := congrArg Subtype.val h
    have h2 : Circle.exp q.2 = Circle.exp q'.2 := by
      ext1
      rw [Circle.coe_exp, Circle.coe_exp, ← (flow_mem_angular q.1.2 q.2).2,
        ← (flow_mem_angular q'.1.2 q'.2).2]
      simp only [h1]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h2
    refine ⟨n, ?_, hn⟩
    rw [← flow_neg_flow q.2 q.1, h1, ← flow_add, hn]
    congr 1; push_cast; ring
  · rintro ⟨n, h1, h2⟩
    ext1
    change flow q.2 q.1 = flow q'.2 q'.1
    rw [h1, h2, ← flow_add]
    congr 1; push_cast; ring

/-- A section of the covering near a given point. -/
def localSection (J : Set ℝ) (t₀ : ℝ) (x : region J) : fibre J × ℝ :=
  (⟨flow (-arcAngle t₀ x) x, flow_neg_mem_fibre (mem_angular_arcAngle t₀ x.2)⟩, arcAngle t₀ x)

theorem cover_localSection {J : Set ℝ} (t₀ : ℝ) (x : region J) :
    cover J (localSection J t₀ x) = x := by
  ext1; exact flow_flow_neg _ _

theorem continuousAt_localSection {J : Set ℝ} (x : region J) :
    ContinuousAt (localSection J (Complex.arg (poly x))) x := by
  have hs : Complex.exp (-(Complex.arg (poly x) : ℝ) * I) * poly x ∈ Complex.slitPlane := by
    have h : Complex.exp (-(Complex.arg (poly x) : ℝ) * I) * poly x = (‖poly x‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (poly x)]
      rw [mul_left_comm, Complex.norm_mul_exp_arg_mul_I, ← Complex.exp_add]
      simp
    rw [h]
    exact Complex.ofReal_mem_slitPlane.mpr (norm_pos_iff.mpr x.2.2.1)
  have h : ContinuousAt (fun x' : region J => arcAngle (Complex.arg (poly x)) x') x :=
    (continuousAt_arcAngle hs).comp continuousAt_subtypeVal
  refine ContinuousAt.prodMk ?_ h
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  exact continuous_flow.continuousAt.comp (h.neg.prodMk continuousAt_subtypeVal)

theorem isQuotientMap_cover (J : Set ℝ) : Topology.IsQuotientMap (cover J) := by
  rw [Topology.isQuotientMap_iff, Topology.isCoinducing_iff]
  refine ⟨fun s => ⟨fun hs => ?_, fun hs => hs.preimage (cover J).continuous⟩,
    fun x => ⟨_, cover_localSection 0 x⟩⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h := (continuousAt_localSection x).preimage_mem_nhds
    (hs.mem_nhds (by simpa only [mem_preimage, cover_localSection] using hx))
  simpa only [← preimage_comp, Function.comp_def, cover_localSection, preimage_id'] using h

/-- `S ∖ K`, and each of its regions, is the quotient of fibre times line by the action of `ℤ`
through the return map, and the quotient map is a covering. -/
theorem isAddQuotientCoveringMap_cover (J : Set ℝ) :
    letI := deckAction J
    IsAddQuotientCoveringMap (cover J) ℤ := by
  let := deckAction J
  refine { isQuotientMap_cover J with
    continuous_const_vadd := fun n => ?_
    apply_eq_iff_mem_orbit := fun {q q'} => ?_
    disjoint := fun q => ?_ }
  · change Continuous fun q : fibre J × ℝ =>
      ((⟨flow ((-n : ℤ) * (2 * Real.pi)) q.1, (flow_int_mem_fibre (-n)).mpr q.1.2⟩,
        q.2 + n * (2 * Real.pi)) : fibre J × ℝ)
    fun_prop
  · rw [cover_eq_iff]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨n, Prod.ext (Subtype.ext h1.symm) h2.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl, rfl⟩
  · refine ⟨univ ×ˢ Ioo (q.2 - Real.pi) (q.2 + Real.pi),
      prod_mem_nhds univ_mem (Ioo_mem_nhds (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])), fun n => ?_⟩
    rintro ⟨-, ⟨q', hq', rfl⟩, hn⟩
    have h1 : q.2 - Real.pi < q'.2 := hq'.2.1
    have h2 : q'.2 < q.2 + Real.pi := hq'.2.2
    have h3 : q.2 - Real.pi < q'.2 + n * (2 * Real.pi) := hn.2.1
    have h4 : q'.2 + n * (2 * Real.pi) < q.2 + Real.pi := hn.2.2
    have h5 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have h6 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h7 : n < 1 := by exact_mod_cast h5
    have h8 : -1 < n := by exact_mod_cast h6
    omega

theorem isCoveringMap_cover (J : Set ℝ) : IsCoveringMap (cover J) :=
  letI := deckAction J
  (isAddQuotientCoveringMap_cover J).isCoveringMap

/-! ### Maps into the complement with boundary values in the fibre -/

/-- The argument of `f` as a point of the circle. -/
def angle (J : Set ℝ) : C(region J, Circle) where
  toFun x := ⟨poly x / (‖poly x‖ : ℂ), by
    have h := norm_ne_zero_iff.mpr x.2.2.1
    simp [Submonoid.unitSphere, h]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_) _
    exact_mod_cast norm_ne_zero_iff.mpr x.2.2.1

theorem mem_angular_iff {J : Set ℝ} (x : region J) (t : ℝ) :
    ((x : ℂ × ℂ), t) ∈ angular J ↔ Circle.exp t = angle J x := by
  refine ⟨fun h => Circle.ext ?_, fun h => ⟨x.2, ?_⟩⟩
  · rw [Circle.coe_exp]; exact h.2.symm
  · rw [← Circle.coe_exp, h]; rfl

theorem angle_eq_one {J : Set ℝ} {x : region J} (hx : (x : ℂ × ℂ) ∈ fibre J) :
    angle J x = 1 := by
  have h := (mem_angular_iff x 0).mp (by simpa using flow_mem_angular hx 0)
  rw [← h, Circle.exp_zero]

/-- The inclusion of the fibre. -/
def fibreIncl (J : Set ℝ) : C(fibre J, region J) :=
  ⟨inclusion (fibre_subset_region J), continuous_inclusion _⟩

/-- A real argument of `f ∘ g` moves `g` into the fibre along the flow. -/
def toFibre {J : Set ℝ} {A : Type*} [TopologicalSpace A] (g : C(A, region J)) (θ : C(A, ℝ))
    (h : ∀ a, Circle.exp (θ a) = angle J (g a)) : C(A, fibre J) where
  toFun a := ⟨flow (-θ a) (g a), flow_neg_mem_fibre ((mem_angular_iff (g a) (θ a)).mpr (h a))⟩
  continuous_toFun := by fun_prop

/-- Let `g` map a simply connected space into `region J` and a connected subset into the
fibre. Then `g` can be replaced by a map into the fibre without a change on that subset. -/
theorem exists_map_to_fibre {J : Set ℝ} {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] (g : C(A, region J)) {s : Set A}
    (hs : IsConnected s) (hg : ∀ a ∈ s, (g a : ℂ × ℂ) ∈ fibre J) :
    ∃ g' : C(A, fibre J), ∀ a ∈ s, (g' a : ℂ × ℂ) = g a := by
  obtain ⟨a₀, ha₀⟩ := hs.nonempty
  obtain ⟨θ, ⟨hθ₀, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((angle J).comp g) a₀ 0 (by
      rw [Circle.exp_zero, ContinuousMap.comp_apply, angle_eq_one (hg a₀ ha₀)])
  have hθ' : ∀ a, Circle.exp (θ a) = angle J (g a) := fun a => congrFun hθ a
  refine ⟨toFibre g θ hθ', fun a ha => ?_⟩
  have h0 : θ a = 0 := by
    rw [← hθ₀]
    refine Circle.isCoveringMap_exp.constOn_of_comp hs.isPreconnected
      θ.continuous.continuousOn (fun b hb b' hb' => ?_) ha ha₀
    rw [hθ', hθ', angle_eq_one (hg b hb), angle_eq_one (hg b' hb')]
  change flow (-θ a) (g a) = _
  rw [h0, neg_zero, flow_zero]

/-- A disc in the complement of the knot with boundary in the fibre can be replaced by a disc
in the fibre with the same boundary. -/
theorem exists_disc_in_fibre {J : Set ℝ} {g : Space 2 → ℂ × ℂ}
    (hg : ContinuousOn g (closedBall 0 1)) (hm : MapsTo g (closedBall 0 1) (region J))
    (hb : MapsTo g (sphere 0 1) (fibre J)) :
    ∃ g' : Space 2 → ℂ × ℂ, ContinuousOn g' (closedBall 0 1) ∧
      MapsTo g' (closedBall 0 1) (fibre J) ∧ EqOn g' g (sphere 0 1) := by
  have hc : Convex ℝ (closedBall (0 : Space 2) 1) := convex_closedBall 0 1
  have : ContractibleSpace (closedBall (0 : Space 2) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : Space 2) 1) := hc.locallyPathConnectedSpace
  have hsub : sphere (0 : Space 2) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hconn : IsConnected (sphere (0 : Space 2) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let g₁ : C(closedBall (0 : Space 2) 1, region J) :=
    ⟨fun x => ⟨g x, hm x.2⟩, (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _⟩
  have hconn' : IsConnected {x : closedBall (0 : Space 2) 1 | (x : Space 2) ∈ sphere 0 1} := by
    have h := isConnected_iff_connectedSpace.mp hconn
    have h' := isConnected_range (continuous_inclusion hsub)
    rwa [range_inclusion] at h'
  obtain ⟨g₂, h₂⟩ := exists_map_to_fibre g₁ hconn' fun x hx => hb hx
  classical
  refine ⟨fun x => if h : x ∈ closedBall (0 : Space 2) 1 then g₂ ⟨x, h⟩ else 0, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp g₂.continuous).congr fun x => ?_
    simp only [domRestrict_apply, Function.comp_apply, dite_eq_left x.2]
  · intro x hx
    simp only [dite_eq_left hx]
    exact (g₂ ⟨x, hx⟩).2
  · intro x hx
    simp only [dite_eq_left (hsub hx)]
    exact h₂ ⟨x, hsub hx⟩ hx

/-- A homotopy in `region J` that starts in the fibre can be moved into the fibre. The end
map `k` is moved along the flow by a real argument of `f ∘ k`. -/
theorem exists_homotopic_in_fibre {J : Set ℝ} {A : Type*} [TopologicalSpace A]
    (g : C(A, fibre J)) (k : C(A, region J)) (h : ((fibreIncl J).comp g).Homotopic k) :
    ∃ (θ : C(A, ℝ)) (hθ : ∀ a, Circle.exp (θ a) = angle J (k a)),
      g.Homotopic (toFibre k θ hθ) := by
  obtain ⟨H⟩ := h
  have h0 : ∀ a, ((angle J).comp H.toContinuousMap) (0, a) =
      Circle.exp ((ContinuousMap.const A (0 : ℝ)) a) := by
    intro a
    change angle J (H (0, a)) = Circle.exp 0
    rw [H.apply_zero, Circle.exp_zero]
    exact angle_eq_one (g a).2
  let Θ : C(unitInterval × A, ℝ) := Circle.isCoveringMap_exp.liftHomotopy
    ((angle J).comp H.toContinuousMap) (ContinuousMap.const A (0 : ℝ)) h0
  have hΘ : ∀ p, Circle.exp (Θ p) = angle J (H p) := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ h0) p
  have hΘ0 : ∀ a, Θ (0, a) = 0 := fun a =>
    Circle.isCoveringMap_exp.liftHomotopy_zero _ _ h0 a
  refine ⟨⟨fun a => Θ (1, a), by fun_prop⟩, fun a => ?_, ⟨⟨toFibre H.toContinuousMap Θ hΘ,
    fun a => ?_, fun a => ?_⟩⟩⟩
  · change Circle.exp (Θ (1, a)) = _
    rw [hΘ, H.apply_one]
  · ext1
    change flow (-Θ (0, a)) (H (0, a)) = g a
    rw [hΘ0, neg_zero, flow_zero, H.apply_zero]
    rfl
  · ext1
    change flow (-Θ (1, a)) (H (1, a)) = flow (-Θ (1, a)) (k a)
    rw [H.apply_one]

/-- A map from a connected space into the fibre that is contractible in `region J` is
contractible in the fibre. In particular this holds for loops. -/
theorem nullhomotopic_in_fibre {J : Set ℝ} {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] (g : C(A, fibre J)) (h : ((fibreIncl J).comp g).Nullhomotopic) :
    g.Nullhomotopic := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨θ, hθ, hg⟩ := exists_homotopic_in_fibre g _ hx
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · let y : fibre J := ⟨_, flow_neg_mem_fibre (mem_angular_arcAngle 0 x.2)⟩
    have h1 : ContinuousMap.const A y = g := ContinuousMap.ext fun a => hA.elim a
    refine ⟨y, ?_⟩
    rw [h1]
  · refine ⟨toFibre _ θ hθ a₀, ?_⟩
    have h2 : toFibre _ θ hθ = ContinuousMap.const A (toFibre _ θ hθ a₀) := by
      ext1 a
      ext1
      have h1 : θ a = θ a₀ := Circle.isCoveringMap_exp.constOn_of_comp isPreconnected_univ
        θ.continuous.continuousOn (fun b _ b' _ => by rw [hθ, hθ]; rfl)
        (mem_univ a) (mem_univ a₀)
      change flow (-θ a) x = flow (-θ a₀) x
      rw [h1]
    rw [← h2]
    exact hg

/-- Maps from a connected space into the fibre that are homotopic in `region J` relative to a
nonempty set are homotopic in the fibre relative to this set. -/
theorem homotopicRel_in_fibre {J : Set ℝ} {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {g k : C(A, fibre J)} {s : Set A} (hs : s.Nonempty)
    (h : ((fibreIncl J).comp g).HomotopicRel ((fibreIncl J).comp k) s) :
    g.HomotopicRel k s := by
  obtain ⟨H⟩ := h
  obtain ⟨a₀, ha₀⟩ := hs
  have h0 : ∀ a, ((angle J).comp H.toContinuousMap) (0, a) =
      Circle.exp ((ContinuousMap.const A (0 : ℝ)) a) := by
    intro a
    change angle J (H (0, a)) = Circle.exp 0
    rw [H.apply_zero, Circle.exp_zero]
    exact angle_eq_one (g a).2
  let Θ : C(unitInterval × A, ℝ) := Circle.isCoveringMap_exp.liftHomotopy
    ((angle J).comp H.toContinuousMap) (ContinuousMap.const A (0 : ℝ)) h0
  have hΘ : ∀ p, Circle.exp (Θ p) = angle J (H p) := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts _ _ h0) p
  have hΘ0 : ∀ a, Θ (0, a) = 0 := fun a =>
    Circle.isCoveringMap_exp.liftHomotopy_zero _ _ h0 a
  have hfix : ∀ t, ∀ a ∈ s, H (t, a) = fibreIncl J (g a) := fun t a ha => H.eq_fst t ha
  have hΘs : ∀ t, ∀ a ∈ s, Θ (t, a) = 0 := by
    intro t a ha
    rw [← hΘ0 a]
    refine Circle.isCoveringMap_exp.constOn_of_comp (g := fun t => Θ (t, a))
      isPreconnected_univ (by fun_prop) (fun b _ b' _ => ?_) (mem_univ t) (mem_univ 0)
    rw [hΘ, hΘ, hfix _ a ha, hfix _ a ha]
  have hΘ1 : ∀ a, Θ (1, a) = 0 := by
    intro a
    rw [← hΘs 1 a₀ ha₀]
    refine Circle.isCoveringMap_exp.constOn_of_comp (g := fun a => Θ (1, a))
      isPreconnected_univ (by fun_prop) (fun b _ b' _ => ?_) (mem_univ a) (mem_univ a₀)
    rw [hΘ, hΘ, H.apply_one, H.apply_one]
    exact (angle_eq_one (k b).2).trans (angle_eq_one (k b').2).symm
  refine ⟨⟨⟨toFibre H.toContinuousMap Θ hΘ, fun a => ?_, fun a => ?_⟩, fun t a ha => ?_⟩⟩
  · ext1
    change flow (-Θ (0, a)) (H (0, a)) = g a
    rw [hΘ0, neg_zero, flow_zero, H.apply_zero]
    rfl
  · ext1
    change flow (-Θ (1, a)) (H (1, a)) = k a
    rw [hΘ1, neg_zero, flow_zero, H.apply_one]
    rfl
  · ext1
    change flow (-Θ (t, a)) (H (t, a)) = g a
    rw [hΘs t a ha, neg_zero, flow_zero, hfix t a ha]
    rfl

/-- Paths in the fibre that are homotopic in `region J` with fixed end points are homotopic in
the fibre with fixed end points. -/
theorem path_homotopic_in_fibre {J : Set ℝ} {y₀ y₁ : fibre J} {p q : Path y₀ y₁}
    (h : (p.map (fibreIncl J).continuous).Homotopic (q.map (fibreIncl J).continuous)) :
    p.Homotopic q :=
  homotopicRel_in_fibre (g := p.toContinuousMap) (k := q.toContinuousMap)
    (s := {0, 1}) ⟨0, by simp⟩ h

/-- The inclusion of the fibre into `region J` is injective on fundamental groups. -/
theorem injective_fundamentalGroup_fibre {J : Set ℝ} (y : fibre J) :
    Function.Injective (FundamentalGroup.map (fibreIncl J) y) := by
  intro a b h
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have h1 : (Path.Homotopic.Quotient.mk p).map (fibreIncl J) =
      (Path.Homotopic.Quotient.mk q).map (fibreIncl J) := by
    rw [hp, hq]; exact congrArg FundamentalGroup.toPath h
  have h2 : p.Homotopic q :=
    path_homotopic_in_fibre (Path.Homotopic.Quotient.eq.mp h1)
  have h3 := Path.Homotopic.Quotient.eq.mpr h2
  rw [hp, hq] at h3
  exact congrArg FundamentalGroup.fromPath h3

/-! ### The mapping torus -/

/-- The gluing `(y,1) ∼ (R y, 0)` of fibre times `[0,1]` by the return map `R`. -/
def glue (J : Set ℝ) (p q : fibre J × unitInterval) : Prop :=
  p.2 = 1 ∧ q.2 = 0 ∧ (q.1 : ℂ × ℂ) = monodromy p.1

/-- The map `(y,s) ↦ flow (2πs) y`. -/
def torusMap (J : Set ℝ) : C(fibre J × unitInterval, region J) where
  toFun q := ⟨flow (2 * Real.pi * q.2) q.1,
    flow_mem_region.mpr (fibre_subset_region J q.1.2)⟩
  continuous_toFun := by fun_prop

theorem torusMap_glue {J : Set ℝ} {p q : fibre J × unitInterval} (h : glue J p q) :
    torusMap J p = torusMap J q := by
  obtain ⟨h1, h2, h3⟩ := h
  ext1
  change flow (2 * Real.pi * p.2) p.1 = flow (2 * Real.pi * q.2) q.1
  rw [h1, h2, h3, ← flow_two_pi]
  simp

theorem torusMap_surjective (J : Set ℝ) : Function.Surjective (torusMap J) := by
  intro x
  have hm := mem_angular_arcAngle Real.pi x.2
  have h1 := Complex.neg_pi_lt_arg (Complex.exp (-Real.pi * I) * poly x)
  have h2 := Complex.arg_le_pi (Complex.exp (-Real.pi * I) * poly x)
  have hpi := Real.pi_pos
  have h3 : 0 ≤ arcAngle Real.pi x := by unfold arcAngle; linarith
  have h4 : arcAngle Real.pi x ≤ 2 * Real.pi := by unfold arcAngle; linarith
  refine ⟨(⟨_, flow_neg_mem_fibre hm⟩, ⟨arcAngle Real.pi x / (2 * Real.pi),
    by positivity, (div_le_one (by positivity)).mpr h4⟩), ?_⟩
  ext1
  change flow (2 * Real.pi * (arcAngle Real.pi x / (2 * Real.pi)))
    (flow (-arcAngle Real.pi x) x) = x
  rw [mul_div_cancel₀ _ (by positivity), flow_flow_neg]

/-- Only the points `(y,1)` and `(R y, 0)` are identified. -/
theorem torusMap_eq_iff {J : Set ℝ} {p q : fibre J × unitInterval} :
    torusMap J p = torusMap J q ↔ p = q ∨ glue J p q ∨ glue J q p := by
  constructor
  · intro h
    have hc : cover J (p.1, 2 * Real.pi * p.2) = cover J (q.1, 2 * Real.pi * q.2) := h
    obtain ⟨n, h1, h2⟩ := cover_eq_iff.mp hc
    have hpi := Real.pi_pos
    have hp0 := p.2.2.1
    have hp1 := p.2.2.2
    have hq0 := q.2.2.1
    have hq1 := q.2.2.2
    have h3 : (p.2 : ℝ) = q.2 + n := by
      have h4 : 2 * Real.pi * ((p.2 : ℝ) - (q.2 + n)) = 0 := by
        change 2 * Real.pi * (p.2 : ℝ) = 2 * Real.pi * (q.2 : ℝ) + n * (2 * Real.pi) at h2
        linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · linarith
      · linarith
    have h5 : (n : ℝ) ≤ 1 := by linarith
    have h6 : (-1 : ℝ) ≤ n := by linarith
    have h7 : n ≤ 1 := by exact_mod_cast h5
    have h8 : -1 ≤ n := by exact_mod_cast h6
    change (p.1 : ℂ × ℂ) = flow ((-n : ℤ) * (2 * Real.pi)) q.1 at h1
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
      · ext1; push_cast at h3; change (q.2 : ℝ) = 1; linarith
      · ext1; push_cast at h3; change (p.2 : ℝ) = 0; linarith
      · rw [h1, ← flow_two_pi]; congr 1; push_cast; ring
    · refine Or.inl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · rw [h1]; simp
      · rw [h3]; simp
    · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
      · ext1; push_cast at h3; change (p.2 : ℝ) = 1; linarith
      · ext1; push_cast at h3; change (q.2 : ℝ) = 0; linarith
      · rw [h1, ← flow_two_pi, ← flow_add]
        symm
        convert flow_zero (q.1 : ℂ × ℂ) using 2
        push_cast; ring
  · rintro (rfl | h | h)
    · rfl
    · exact torusMap_glue h
    · exact (torusMap_glue h).symm

/-- Pairs `(x,s)` such that `2πs` is an argument of `f(x)`. -/
def angularInterval (J : Set ℝ) : Set (region J × unitInterval) :=
  {p | Circle.exp (2 * Real.pi * p.2) = angle J p.1}

def angularIntervalHomeo (J : Set ℝ) : fibre J × unitInterval ≃ₜ angularInterval J where
  toFun q := ⟨(torusMap J q, q.2), (mem_angular_iff _ _).mp (flow_mem_angular q.1.2 _)⟩
  invFun p := (⟨flow (-(2 * Real.pi * p.1.2)) p.1.1,
    flow_neg_mem_fibre ((mem_angular_iff p.1.1 _).mpr p.2)⟩, p.1.2)
  left_inv q := Prod.ext (Subtype.ext (flow_neg_flow _ _)) rfl
  right_inv p := Subtype.ext (Prod.ext (Subtype.ext (flow_flow_neg _ _)) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isClosedMap_torusMap (J : Set ℝ) : IsClosedMap (torusMap J) := by
  have h : IsClosed (angularInterval J) := isClosed_eq (by fun_prop) (by fun_prop)
  exact isClosedMap_fst_of_compactSpace.comp
    (h.isClosedEmbedding_subtypeVal.isClosedMap.comp (angularIntervalHomeo J).isClosedMap)

/-- The region `{x ∈ S : f(x) ≠ 0, |f(x)| ∈ J}` is the mapping torus of the return map on the
fibre `{x ∈ S : f(x) > 0, f(x) ∈ J}`. For `J = [ε,∞)` this is the description of `X`. -/
def mappingTorusHomeo (J : Set ℝ) : Quot (glue J) ≃ₜ region J :=
  Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (Quot.lift (torusMap J) fun _ _ h => torusMap_glue h) (by
      constructor
      · intro a b
        induction a using Quot.ind with | mk p =>
        induction b using Quot.ind with | mk q =>
        intro h
        rcases torusMap_eq_iff.mp h with rfl | h | h
        · rfl
        · exact Quot.sound h
        · exact (Quot.sound h).symm
      · intro x
        obtain ⟨p, hp⟩ := torusMap_surjective J x
        exact ⟨Quot.mk _ p, hp⟩))
    (continuous_quot_lift _ (torusMap J).continuous)
    (by
      intro C hC
      have h := isClosedMap_torusMap J _ (hC.preimage continuous_quot_mk)
      convert h using 1
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        induction a using Quot.ind with | mk p =>
        exact ⟨p, ha, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quot.mk _ p, hp, rfl⟩)

theorem mappingTorusHomeo_mk {J : Set ℝ} (y : fibre J) (s : unitInterval) :
    (mappingTorusHomeo J (Quot.mk _ (y, s)) : ℂ × ℂ) = flow (2 * Real.pi * s) y := rfl

/-! ### The weighted scaling -/

/-- The scaling `(u,v) ↦ (ℓ³u, ℓ²v)`. -/
def dilate (l : ℝ) (x : ℂ × ℂ) : ℂ × ℂ := ((l : ℂ) ^ 3 * x.1, (l : ℂ) ^ 2 * x.2)

@[fun_prop]
theorem continuous_dilate : Continuous fun q : ℝ × (ℂ × ℂ) => dilate q.1 q.2 := by
  unfold dilate; fun_prop

@[simp] theorem dilate_one (x : ℂ × ℂ) : dilate 1 x = x := by simp [dilate]

theorem dilate_mul (a b : ℝ) (x : ℂ × ℂ) : dilate (a * b) x = dilate a (dilate b x) := by
  unfold dilate
  ext1 <;> (push_cast; ring)

theorem dilate_eq_zero {l : ℝ} (hl : l ≠ 0) {x : ℂ × ℂ} : dilate l x = 0 ↔ x = 0 := by
  simp [dilate, Prod.ext_iff, hl]

/-- The scaling multiplies `f` by `ℓ⁶`. -/
theorem poly_dilate (l : ℝ) (x : ℂ × ℂ) : poly (dilate l x) = (l : ℂ) ^ 6 * poly x := by
  unfold poly dilate; ring

/-- The scaling commutes with the flow. -/
theorem flow_dilate (t l : ℝ) (x : ℂ × ℂ) : flow t (dilate l x) = dilate l (flow t x) := by
  unfold flow dilate
  ext1 <;> ring

/-- The scaling commutes with the return map. -/
theorem monodromy_dilate (l : ℝ) (x : ℂ × ℂ) :
    monodromy (dilate l x) = dilate l (monodromy x) := by
  rw [← flow_two_pi, ← flow_two_pi, flow_dilate]

/-- The square of the norm of `(ℓ³u, ℓ²v)`. -/
def sqNorm (l : ℝ) (x : ℂ × ℂ) : ℝ := l ^ 6 * ‖x.1‖ ^ 2 + l ^ 4 * ‖x.2‖ ^ 2

theorem dilate_mem_threeSphere {l : ℝ} {x : ℂ × ℂ} :
    dilate l x ∈ threeSphere ↔ sqNorm l x = 1 := by
  have h1 : (|l| ^ 3) ^ 2 = l ^ 6 := by rw [← pow_mul, Even.pow_abs (by decide)]
  have h2 : (|l| ^ 2) ^ 2 = l ^ 4 := by rw [← pow_mul, Even.pow_abs (by decide)]
  simp only [threeSphere, dilate, sqNorm, mem_ofPred_eq, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, h1, h2]

@[fun_prop]
theorem continuous_sqNorm : Continuous fun q : ℝ × (ℂ × ℂ) => sqNorm q.1 q.2 := by
  unfold sqNorm; fun_prop

theorem sqNorm_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {x : ℂ × ℂ} (hx : x ≠ 0) :
    sqNorm a x < sqNorm b x := by
  have h6 : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha (by norm_num)
  unfold sqNorm
  by_cases h1 : x.1 = 0
  · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
    have h3 : 0 < ‖x.2‖ ^ 2 := by positivity
    simp only [h1, norm_zero]
    nlinarith
  · have h3 : 0 < ‖x.1‖ ^ 2 := by positivity
    have h5 : 0 ≤ ‖x.2‖ ^ 2 := by positivity
    nlinarith

theorem exists_scale {x : ℂ × ℂ} (hx : x ≠ 0) : ∃ l : ℝ, 0 < l ∧ sqNorm l x = 1 := by
  have hN : 0 < ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
    have h := sqNorm_lt le_rfl zero_lt_one hx
    simpa [sqNorm] using h
  set N := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 with hNdef
  let b : ℝ := max 1 (1 / N)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb2 : 1 ≤ b * N := by
    have h : 1 / N ≤ b := le_max_right _ _
    rwa [div_le_iff₀ hN] at h
  have hb : 1 ≤ sqNorm b x := by
    have h4 : b ≤ b ^ 4 := le_self_pow₀ hb1 (by norm_num)
    have h6 : b ≤ b ^ 6 := le_self_pow₀ hb1 (by norm_num)
    have h7 : b * ‖x.1‖ ^ 2 ≤ b ^ 6 * ‖x.1‖ ^ 2 := by gcongr
    have h8 : b * ‖x.2‖ ^ 2 ≤ b ^ 4 * ‖x.2‖ ^ 2 := by gcongr
    unfold sqNorm
    rw [hNdef] at hb2
    linarith
  have h0 : sqNorm 0 x = 0 := by simp [sqNorm]
  have hc : ContinuousOn (fun l => sqNorm l x) (Icc 0 b) := by
    apply Continuous.continuousOn; fun_prop
  obtain ⟨l, hl, hl1⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ b) hc
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp only [h0]; exact zero_le_one, hb⟩)
  refine ⟨l, lt_of_le_of_ne hl.1 fun h => ?_, hl1⟩
  change sqNorm l x = 1 at hl1
  rw [← h, h0] at hl1
  exact zero_ne_one hl1

/-- The factor that moves a point `x ≠ 0` along the scaling into the sphere. -/
def scale (x : ℂ × ℂ) : ℝ := open Classical in if h : x ≠ 0 then (exists_scale h).choose else 1

theorem scale_spec {x : ℂ × ℂ} (hx : x ≠ 0) : 0 < scale x ∧ sqNorm (scale x) x = 1 := by
  unfold scale
  rw [dite_eq_left hx]
  exact (exists_scale hx).choose_spec

theorem scale_eq {x : ℂ × ℂ} (hx : x ≠ 0) {l : ℝ} (hl : 0 < l) (h : sqNorm l x = 1) :
    scale x = l := by
  obtain ⟨h1, h2⟩ := scale_spec hx
  rcases lt_trichotomy (scale x) l with h3 | h3 | h3
  · have := sqNorm_lt h1.le h3 hx; linarith
  · exact h3
  · have := sqNorm_lt hl.le h3 hx; linarith

theorem dilate_scale_mem {x : ℂ × ℂ} (hx : x ≠ 0) : dilate (scale x) x ∈ threeSphere :=
  dilate_mem_threeSphere.mpr (scale_spec hx).2

theorem ne_zero_of_poly {x : ℂ × ℂ} (hx : poly x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hx (by simp [poly])

theorem scale_dilate {y : ℂ × ℂ} (hy : y ∈ threeSphere) {l : ℝ} (hl : 0 < l) :
    scale (dilate l y) = l⁻¹ := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp [threeSphere] at hy
  refine scale_eq ((dilate_eq_zero hl.ne').not.mpr hy0) (inv_pos.mpr hl) ?_
  rw [← dilate_mem_threeSphere, ← dilate_mul, inv_mul_cancel₀ hl.ne', dilate_one]
  exact hy

/-- The factor depends continuously on the point. -/
theorem continuousAt_scale {x : ℂ × ℂ} (hx : x ≠ 0) : ContinuousAt scale x := by
  obtain ⟨h1, h2⟩ := scale_spec hx
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_ne.mem_nhds hx
  have hc : ∀ l : ℝ, ContinuousAt (fun y => sqNorm l y) x := fun l => by
    apply Continuous.continuousAt; fun_prop
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases ha0 : a < 0
    · filter_upwards [hne] with y hy
      exact ha0.trans (scale_spec hy).1
    · have h3 := sqNorm_lt (not_lt.mp ha0) ha hx
      rw [h2] at h3
      filter_upwards [hne, (hc a).eventually_lt continuousAt_const h3] with y hy hy1
      by_contra h
      rcases (not_lt.mp h).lt_or_eq with h4 | h4
      · have := sqNorm_lt (scale_spec hy).1.le h4 hy
        linarith [(scale_spec hy).2]
      · rw [← h4, (scale_spec hy).2] at hy1
        exact lt_irrefl _ hy1
  · have h3 := sqNorm_lt h1.le hb hx
    rw [h2] at h3
    filter_upwards [hne, continuousAt_const.eventually_lt (hc b) h3] with y hy hy1
    by_contra h
    rcases (not_lt.mp h).lt_or_eq with h4 | h4
    · have := sqNorm_lt (h1.trans hb).le h4 hy
      linarith [(scale_spec hy).2]
    · rw [h4, (scale_spec hy).2] at hy1
      exact lt_irrefl _ hy1

/-! ### The fibre and the affine curve -/

/-- The part of the affine curve `u² + v³ = 1` where the sixth power of the scaling factor
lies in `J`. -/
def curve (J : Set ℝ) : Set (ℂ × ℂ) := {x | poly x = 1 ∧ scale x ^ 6 ∈ J}

theorem curve_univ : curve univ = {x : ℂ × ℂ | x.1 ^ 2 + x.2 ^ 3 = 1} := by
  ext x; simp [curve, poly]

theorem curve_ne_zero {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ curve J) : x ≠ 0 :=
  ne_zero_of_poly (by rw [hx.1]; exact one_ne_zero)

/-- The factor `f^{-1/6}`. -/
def shrink (x : ℂ × ℂ) : ℝ := ‖poly x‖ ^ (-(1 / 6) : ℝ)

theorem shrink_pos {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ fibre J) : 0 < shrink x :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (fibre_subset_region J hx).2.1) _

theorem shrink_pow (x : ℂ × ℂ) : shrink x ^ 6 = ‖poly x‖⁻¹ := by
  have h : 0 ≤ ‖poly x‖ := norm_nonneg _
  unfold shrink
  rw [← Real.rpow_natCast, ← Real.rpow_mul h, ← Real.rpow_neg_one]
  norm_num

theorem dilate_shrink_mem {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ fibre J) :
    dilate (shrink x) x ∈ curve J := by
  have h0 : ‖poly x‖ ≠ 0 := norm_ne_zero_iff.mpr (fibre_subset_region J hx).2.1
  constructor
  · rw [poly_dilate, ← Complex.ofReal_pow, shrink_pow x, (mem_fibre_iff.mp hx).2]
    rw [Complex.norm_real, norm_norm, ← Complex.ofReal_mul, inv_mul_cancel₀ h0,
      Complex.ofReal_one]
  · rw [scale_dilate hx.1 (shrink_pos hx), inv_pow, shrink_pow x, inv_inv]
    exact hx.2.2.2

theorem poly_dilate_scale {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ curve J) :
    poly (dilate (scale x) x) = ((scale x ^ 6 : ℝ) : ℂ) := by
  rw [poly_dilate, hx.1, mul_one, Complex.ofReal_pow]

theorem dilate_scale_mem_fibre {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ curve J) :
    dilate (scale x) x ∈ fibre J := by
  have hs := (scale_spec (curve_ne_zero hx)).1
  refine ⟨dilate_scale_mem (curve_ne_zero hx), ?_, ?_, ?_⟩
  · rw [poly_dilate_scale hx, Complex.ofReal_re]; positivity
  · rw [poly_dilate_scale hx, Complex.ofReal_im]
  · rw [poly_dilate_scale hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hx.2

theorem shrink_dilate_scale {J : Set ℝ} {x : ℂ × ℂ} (hx : x ∈ curve J) :
    shrink (dilate (scale x) x) = (scale x)⁻¹ := by
  have hs := (scale_spec (curve_ne_zero hx)).1
  unfold shrink
  rw [poly_dilate_scale hx, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_neg_one]
  norm_num

/-- The scaling identifies the positive fibre in the sphere with the affine curve
`u² + v³ = 1`. On the fibre `f` is the sixth power of the scaling factor of the affine point. -/
def radialHomeo (J : Set ℝ) : fibre J ≃ₜ curve J where
  toFun x := ⟨dilate (shrink x) x, dilate_shrink_mem x.2⟩
  invFun x := ⟨dilate (scale x) x, dilate_scale_mem_fibre x.2⟩
  left_inv x := by
    ext1
    change dilate (scale (dilate (shrink x) x)) (dilate (shrink x) x) = x
    rw [scale_dilate x.2.1 (shrink_pos x.2), ← dilate_mul,
      inv_mul_cancel₀ (shrink_pos x.2).ne', dilate_one]
  right_inv x := by
    ext1
    change dilate (shrink (dilate (scale x) x)) (dilate (scale x) x) = x
    rw [shrink_dilate_scale x.2, ← dilate_mul,
      inv_mul_cancel₀ (scale_spec (curve_ne_zero x.2)).1.ne', dilate_one]
  continuous_toFun := by
    have h : Continuous fun x : fibre J => shrink x := by
      unfold shrink
      refine Continuous.rpow_const (by fun_prop) fun x => Or.inl ?_
      exact norm_ne_zero_iff.mpr (fibre_subset_region J x.2).2.1
    exact (continuous_dilate.comp (h.prodMk continuous_subtypeVal)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun x : curve J => scale x :=
      continuous_iff_continuousAt.mpr fun x =>
        (continuousAt_scale (curve_ne_zero x.2)).comp continuousAt_subtypeVal
    exact (continuous_dilate.comp (h.prodMk continuous_subtypeVal)).subtype_mk _

theorem poly_monodromy (x : ℂ × ℂ) : poly (monodromy x) = poly x := by
  rw [← flow_two_pi, poly_flow]
  push_cast
  rw [Complex.exp_two_pi_mul_I, one_mul]

/-- The identification with the affine curve commutes with the return map. -/
theorem radialHomeo_monodromy {J : Set ℝ} (x : fibre J) :
    (radialHomeo J ⟨monodromy x, monodromy_mem_fibre.mpr x.2⟩ : ℂ × ℂ) =
      monodromy (radialHomeo J x) := by
  change dilate (shrink (monodromy x)) (monodromy x) = monodromy (dilate (shrink x) x)
  rw [monodromy_dilate]
  unfold shrink
  rw [poly_monodromy]

/-- On the fibre, `f` is the sixth power of the scaling factor of the affine point. -/
theorem poly_radialHomeo_symm {J : Set ℝ} (x : curve J) :
    poly ((radialHomeo J).symm x : ℂ × ℂ) = ((scale x ^ 6 : ℝ) : ℂ) :=
  poly_dilate_scale x.2

/-! ### The statements for the complement and for the exterior of the tube -/

theorem fibre_univ :
    fibre univ = {x | x ∈ threeSphere ∧ 0 < (poly x).re ∧ (poly x).im = 0} := by
  ext x; simp [fibre]

/-- `S ∖ K` is the mapping torus of the return map `(u,v) ↦ (-u, e^{2πi/3} v)` on the
fibre `S ∩ {f > 0}`. -/
def complementHomeo : Quot (glue univ) ≃ₜ (threeSphere \ knot : Set (ℂ × ℂ)) :=
  (mappingTorusHomeo univ).trans (Homeomorph.setCongr region_univ)

/-- The exterior `X = S ∖ {|f| < ε}` is the mapping torus of the return map on
`F = X ∩ {f > 0}`. -/
def exteriorHomeo {ε : ℝ} (hε : 0 < ε) :
    Quot (glue (Ici ε)) ≃ₜ (threeSphere \ {x | ‖poly x‖ < ε} : Set (ℂ × ℂ)) :=
  (mappingTorusHomeo (Ici ε)).trans (Homeomorph.setCongr (region_Ici hε))

/-- If the boundary of a disc in `S ∖ K` lies in the fibre `S ∩ {f > 0}`, then it also bounds
a disc in this fibre. -/
theorem exists_disc_of_disc_in_complement {g : Space 2 → ℂ × ℂ}
    (hg : ContinuousOn g (closedBall 0 1))
    (hm : MapsTo g (closedBall 0 1) (threeSphere \ knot))
    (hb : ∀ x ∈ sphere (0 : Space 2) 1, 0 < (poly (g x)).re ∧ (poly (g x)).im = 0) :
    ∃ g' : Space 2 → ℂ × ℂ, ContinuousOn g' (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : Space 2) 1,
        g' x ∈ threeSphere ∧ 0 < (poly (g' x)).re ∧ (poly (g' x)).im = 0) ∧
      EqOn g' g (sphere 0 1) := by
  rw [← region_univ] at hm
  obtain ⟨g', h1, h2, h3⟩ := exists_disc_in_fibre hg hm fun x hx =>
    ⟨(hm (sphere_subset_closedBall hx)).1, (hb x hx).1, (hb x hx).2, mem_univ _⟩
  exact ⟨g', h1, fun x hx => ⟨(h2 hx).1, (h2 hx).2.1, (h2 hx).2.2.1⟩, h3⟩

/-- The same statement on the affine curve `u² + v³ = 1`: if the boundary values of a disc in
`S ∖ K` lie in `{f > 0}`, then their images under the radial identification bound a disc in
the curve. -/
theorem exists_disc_in_curve {g : Space 2 → ℂ × ℂ}
    (hg : ContinuousOn g (closedBall 0 1))
    (hm : MapsTo g (closedBall 0 1) (threeSphere \ knot))
    (hb : ∀ x ∈ sphere (0 : Space 2) 1, 0 < (poly (g x)).re ∧ (poly (g x)).im = 0) :
    ∃ g' : Space 2 → ℂ × ℂ, ContinuousOn g' (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : Space 2) 1, (g' x).1 ^ 2 + (g' x).2 ^ 3 = 1) ∧
      ∀ x ∈ sphere (0 : Space 2) 1, g' x = dilate (shrink (g x)) (g x) := by
  obtain ⟨g', h1, h2, h3⟩ := exists_disc_of_disc_in_complement hg hm hb
  have hf : ∀ x ∈ closedBall (0 : Space 2) 1, g' x ∈ fibre univ := fun x hx => by
    rw [fibre_univ]; exact h2 x hx
  refine ⟨fun x => dilate (shrink (g' x)) (g' x), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h : ContinuousOn (fun x => shrink (g' x)) (closedBall 0 1) := by
      unfold shrink
      refine ContinuousOn.rpow_const ((continuous_poly.comp_continuousOn h1).norm)
        fun x hx => Or.inl ?_
      exact norm_ne_zero_iff.mpr (fibre_subset_region univ (hf x hx)).2.1
    exact continuous_dilate.comp_continuousOn (h.prodMk h1)
  · exact (dilate_shrink_mem (hf x hx)).1
  · change dilate (shrink (g' x)) (g' x) = _
    rw [h3 hx]

end Trefoil
end Elastic
