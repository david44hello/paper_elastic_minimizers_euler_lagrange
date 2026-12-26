-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-!
# Planar Disc and Circle Geometry (Lemma 6.2)

Self-contained Euclidean plane geometry for intersections of discs and circles in `Space 2`,
with the reference disc normalized to `closedBall 0 r`:
* Orthonormal frames and quarter-turn rotation `perp` in `Space 2`.
* Constant-speed trigonometric parametrization `circleMap` of circles and circular arcs.
* Classification of `sphere c₁ r₁ ∩ sphere c₂ r₂` for distinct circles (at most two points) and
  `sphere c₁ r₁ ∩ closedBall c₂ r₂` (empty, singleton, nondegenerate circular arc, or full circle).
* Connectedness, path-connectedness, compactness, diameter, arc-length, and endpoint structure
  for Lemma 6.2(i) and (iii).
* Radical-axis proof of the two-disc intersection property Lemma 6.2(ii).
* Full finite-family statement of Lemma 6.2.
-/

section PlaneFrame

lemma space2_ext {z₁ z₂ : Space 2} (h0 : z₁ 0 = z₂ 0) (h1 : z₁ 1 = z₂ 1) : z₁ = z₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma space2_norm_sq (z : Space 2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma space2_dist_sq (u v : Space 2) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, space2_norm_sq]
  rfl

lemma space2_inner (u v : Space 2) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma real_inner_smul_left (a : ℝ) (u v : Space 2) :
    inner ℝ (a • u) v = a * inner ℝ u v := by
  rw [inner_smul_left]
  simp

/-- Quarter-turn counterclockwise rotation in `Space 2`. -/
def perp (v : Space 2) : Space 2 := !₂[-v 1, v 0]

@[simp] lemma perp_ofLp_zero (v : Space 2) : (perp v).ofLp 0 = -v.ofLp 1 := rfl
@[simp] lemma perp_ofLp_one (v : Space 2) : (perp v).ofLp 1 = v.ofLp 0 := rfl

@[simp]
lemma norm_perp (v : Space 2) : ‖perp v‖ = ‖v‖ := by
  have h : ‖perp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [space2_norm_sq, space2_norm_sq]
    simp
    ring
  nlinarith [norm_nonneg (perp v), norm_nonneg v]

@[simp]
lemma inner_self_perp (v : Space 2) : inner ℝ v (perp v) = 0 := by
  rw [space2_inner]
  simp
  ring

@[simp]
lemma inner_perp_self (v : Space 2) : inner ℝ (perp v) v = 0 := by
  rw [space2_inner]
  simp
  ring

lemma ortho_decomp {u : Space 2} (hu : ‖u‖ = 1) (w : Space 2) :
    w = inner ℝ w u • u + inner ℝ w (perp u) • perp u := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← space2_norm_sq, hu, one_pow]
  apply space2_ext
  · simp [space2_inner]
    linear_combination -w.ofLp 0 * hu2
  · simp [space2_inner]
    linear_combination -w.ofLp 1 * hu2

lemma norm_sq_ortho {u : Space 2} (hu : ‖u‖ = 1) (α β : ℝ) :
    ‖α • u + β • perp u‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← space2_norm_sq, hu, one_pow]
  rw [space2_norm_sq]
  simp
  linear_combination (α ^ 2 + β ^ 2) * hu2

lemma inner_ortho_left {u : Space 2} (hu : ‖u‖ = 1) (α β : ℝ) :
    inner ℝ (α • u + β • perp u) u = α := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← space2_norm_sq, hu, one_pow]
  rw [space2_inner]
  simp
  linear_combination α * hu2

lemma inner_ortho_right {u : Space 2} (hu : ‖u‖ = 1) (α β : ℝ) :
    inner ℝ (α • u + β • perp u) (perp u) = β := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← space2_norm_sq, hu, one_pow]
  rw [space2_inner]
  simp
  linear_combination β * hu2

end PlaneFrame

section CircleParam

/-- Constant-speed circular parametrization around centre `c` with radius `a`
and unit reference direction `u`. -/
def circleMap (c : Space 2) (a : ℝ) (u : Space 2) (θ : ℝ) : Space 2 :=
  c + a • (Real.cos θ • u + Real.sin θ • perp u)

lemma continuous_circleMap (c : Space 2) (a : ℝ) (u : Space 2) :
    Continuous (circleMap c a u) := by
  unfold circleMap
  fun_prop

lemma norm_cos_sin_ortho {u : Space 2} (hu : ‖u‖ = 1) (θ : ℝ) :
    ‖Real.cos θ • u + Real.sin θ • perp u‖ = 1 := by
  have hsq : ‖Real.cos θ • u + Real.sin θ • perp u‖ ^ 2 = 1 := by
    rw [norm_sq_ortho hu, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (Real.cos θ • u + Real.sin θ • perp u)]

lemma circleMap_mem_sphere {c : Space 2} {a : ℝ} {u : Space 2}
    (ha : 0 ≤ a) (hu : ‖u‖ = 1) (θ : ℝ) :
    circleMap c a u θ ∈ sphere c a := by
  rw [mem_sphere, dist_eq_norm, circleMap, add_sub_cancel_left, norm_smul,
    norm_cos_sin_ortho hu, mul_one, Real.norm_of_nonneg ha]

lemma dist_circleMap_neg_self {c : Space 2} {a : ℝ} {u : Space 2} {φ : ℝ}
    (ha : 0 ≤ a) (hu : ‖u‖ = 1) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ Real.pi) :
    dist (circleMap c a u (-φ)) (circleMap c a u φ) = 2 * a * Real.sin φ := by
  have hsin : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφ1
  have hdiff : circleMap c a u (-φ) - circleMap c a u φ =
      (0 : ℝ) • u + (-2 * a * Real.sin φ) • perp u := by
    simp only [circleMap, Real.cos_neg, Real.sin_neg]
    module
  have hsq : dist (circleMap c a u (-φ)) (circleMap c a u φ) ^ 2 = (2 * a * Real.sin φ) ^ 2 := by
    rw [dist_eq_norm, hdiff, norm_sq_ortho hu (0 : ℝ) (-2 * a * Real.sin φ)]
    ring
  have hnonneg : 0 ≤ 2 * a * Real.sin φ := by positivity
  nlinarith [dist_nonneg (x := circleMap c a u (-φ)) (y := circleMap c a u φ)]

lemma injOn_circleMap_Icc {c : Space 2} {a : ℝ} {u : Space 2} {φ : ℝ}
    (ha : 0 < a) (hu : ‖u‖ = 1) (hφ : φ < Real.pi) :
    InjOn (circleMap c a u) (Icc (-φ) φ) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have hsub : Real.cos θ₁ • u + Real.sin θ₁ • perp u =
      Real.cos θ₂ • u + Real.sin θ₂ • perp u := by
    have h1 : a • (Real.cos θ₁ • u + Real.sin θ₁ • perp u) =
        a • (Real.cos θ₂ • u + Real.sin θ₂ • perp u) :=
      add_left_cancel hEq
    exact smul_right_injective _ ha.ne' h1
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have := congrArg (fun w => inner ℝ w u) hsub
    simpa [inner_ortho_left hu] using this
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have := congrArg (fun w => inner ℝ w (perp u)) hsub
    simpa [inner_ortho_right hu] using this
  have habs₁ : |θ₁| ∈ Icc (0 : ℝ) Real.pi := by
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
  have habs₂ : |θ₂| ∈ Icc (0 : ℝ) Real.pi := by
    refine ⟨abs_nonneg _, ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hθ₂.1], by linarith [hθ₂.2]⟩
  have habs_eq : |θ₁| = |θ₂| := by
    apply Real.injOn_cos habs₁ habs₂
    rw [Real.cos_abs, Real.cos_abs, hcos]
  rcases abs_eq_abs.mp habs_eq with hsame | hopp
  · exact hsame
  · subst hopp
    rw [Real.sin_neg] at hsin
    have hsin0 : Real.sin θ₂ = 0 := by linarith
    by_cases h0 : θ₂ = 0
    · simp [h0]
    · exfalso
      rcases lt_or_gt_of_ne h0 with hneg | hpos
      · have hpos' : 0 < -θ₂ := neg_pos.mpr hneg
        have hlt' : -θ₂ < Real.pi := by linarith [hθ₂.1]
        have := Real.sin_pos_of_pos_of_lt_pi hpos' hlt'
        rw [Real.sin_neg, hsin0, neg_zero] at this
        exact lt_irrefl 0 this
      · have hlt' : θ₂ < Real.pi := by linarith [hθ₂.2]
        have := Real.sin_pos_of_pos_of_lt_pi hpos hlt'
        rw [hsin0] at this
        exact lt_irrefl 0 this

lemma surj_circleMap_Icc {c : Space 2} {a : ℝ} {u : Space 2}
    (ha : 0 ≤ a) (hu : ‖u‖ = 1) :
    circleMap c a u '' Icc (-Real.pi) Real.pi = sphere c a := by
  ext p
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact circleMap_mem_sphere ha hu θ
  · intro hp
    rw [mem_sphere, dist_eq_norm] at hp
    rcases eq_or_lt_of_le ha with rfl | hapos
    · refine ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
      have hp0 : p = c := sub_eq_zero.mp (norm_eq_zero.mp hp)
      simp [circleMap, hp0]
    · let α := inner ℝ (p - c) u / a
      let β := inner ℝ (p - c) (perp u) / a
      have hdecomp : p - c = (a * α) • u + (a * β) • perp u := by
        have h1 := ortho_decomp hu (p - c)
        have ha1 : a * α = inner ℝ (p - c) u := mul_div_cancel₀ _ hapos.ne'
        have ha2 : a * β = inner ℝ (p - c) (perp u) := mul_div_cancel₀ _ hapos.ne'
        rw [ha1, ha2]
        exact h1
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        have hsq : ‖p - c‖ ^ 2 = a ^ 2 := by rw [hp]
        rw [hdecomp, norm_sq_ortho hu] at hsq
        have : a ^ 2 * (α ^ 2 + β ^ 2) = a ^ 2 * 1 := by linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hapos.ne') this
      have hα1 : -1 ≤ α ∧ α ≤ 1 := ⟨by nlinarith [sq_nonneg β], by nlinarith [sq_nonneg β]⟩
      let θ₀ := if 0 ≤ β then Real.arccos α else -Real.arccos α
      have hθ₀_mem : θ₀ ∈ Icc (-Real.pi) Real.pi := by
        have h0 := Real.arccos_nonneg α
        have h1 := Real.arccos_le_pi α
        by_cases hβ : 0 ≤ β <;> simp [θ₀, hβ] <;> constructor <;> linarith
      refine ⟨θ₀, hθ₀_mem, ?_⟩
      have hcos : Real.cos θ₀ = α := by
        by_cases hβ : 0 ≤ β <;> simp [θ₀, hβ, Real.cos_arccos hα1.1 hα1.2]
      have hsin_arccos : Real.sin (Real.arccos α) = |β| := by
        rw [Real.arccos, Real.sin_pi_div_two_sub, Real.cos_arcsin]
        have : 1 - α ^ 2 = β ^ 2 := by linarith
        rw [this, Real.sqrt_sq_eq_abs]
      have hsin : Real.sin θ₀ = β := by
        by_cases hβ : 0 ≤ β
        · simp [θ₀, hβ, hsin_arccos, abs_of_nonneg hβ]
        · have hβ' : β < 0 := lt_of_not_ge hβ
          simp [θ₀, hβ, hsin_arccos, abs_of_neg hβ']
      rw [circleMap, hcos, hsin, smul_add, smul_smul, smul_smul, ← hdecomp, add_sub_cancel]

lemma unit_e0_norm : ‖(!₂[1, 0] : Space 2)‖ = 1 := by
  have h : ‖(!₂[1, 0] : Space 2)‖ ^ 2 = 1 := by
    rw [space2_norm_sq]
    norm_num
  nlinarith [norm_nonneg (!₂[1, 0] : Space 2)]

lemma isPathConnected_sphere_space2 (c : Space 2) {a : ℝ} (ha : 0 ≤ a) :
    IsPathConnected (sphere c a) := by
  rw [← surj_circleMap_Icc (c := c) ha unit_e0_norm]
  have hI : IsPathConnected (Icc (-Real.pi) Real.pi) :=
    (convex_Icc (-Real.pi) Real.pi).isPathConnected
      ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact hI.image (continuous_circleMap c a !₂[1, 0])

lemma isConnected_sphere_space2 (c : Space 2) {a : ℝ} (ha : 0 ≤ a) :
    IsConnected (sphere c a) :=
  (isPathConnected_sphere_space2 c ha).isConnected

/-- A nondegenerate closed arc of radius `|a|` with distinct endpoints `p` and `q`,
parametrized injectively at speed `|a|` over `[-φ, φ]` for some `φ ∈ (0, π)`. -/
def IsCircularArc (S : Set (Space 2)) (c : Space 2) (a : ℝ) (p q : Space 2) : Prop :=
  p ≠ q ∧ ∃ u : Space 2, ∃ φ : ℝ, ‖u‖ = 1 ∧ 0 < φ ∧ φ < Real.pi ∧
    InjOn (circleMap c a u) (Icc (-φ) φ) ∧
    circleMap c a u '' Icc (-φ) φ = S ∧
    circleMap c a u (-φ) = p ∧ circleMap c a u φ = q

lemma IsCircularArc.endpoints_mem {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) : p ∈ S ∧ q ∈ S := by
  rcases h with ⟨-, u, φ, -, hφ0, -, -, rfl, rfl, rfl⟩
  exact ⟨⟨-φ, ⟨le_rfl, by linarith⟩, rfl⟩, ⟨φ, ⟨by linarith, le_rfl⟩, rfl⟩⟩

lemma IsCircularArc.subset_sphere {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (ha : 0 ≤ a) (h : IsCircularArc S c a p q) : S ⊆ sphere c a := by
  rcases h with ⟨-, u, φ, hu, -, -, -, rfl, -, -⟩
  rintro _ ⟨θ, -, rfl⟩
  exact circleMap_mem_sphere ha hu θ

lemma IsCircularArc.isPathConnected {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) : IsPathConnected S := by
  rcases h with ⟨-, u, φ, -, hφ0, -, -, rfl, -, -⟩
  have hI : IsPathConnected (Icc (-φ) φ) :=
    (convex_Icc (-φ) φ).isPathConnected ⟨0, by linarith, by linarith⟩
  exact hI.image (continuous_circleMap c a u)

lemma IsCircularArc.isConnected {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) : IsConnected S :=
  h.isPathConnected.isConnected

lemma IsCircularArc.isCompact {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) : IsCompact S := by
  rcases h with ⟨-, u, φ, -, -, -, -, rfl, -, -⟩
  exact isCompact_Icc.image (continuous_circleMap c a u)

lemma IsCircularArc.nonempty {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) : S.Nonempty :=
  h.isConnected.nonempty

lemma perp_cos_sin (u : Space 2) (μ : ℝ) :
    perp (Real.cos μ • u + Real.sin μ • perp u) = (-Real.sin μ) • u + Real.cos μ • perp u := by
  apply space2_ext
  · simp
  · simp; ring

lemma circleMap_add (c : Space 2) (a : ℝ) (u : Space 2) (μ t : ℝ) :
    circleMap c a u (μ + t) =
      circleMap c a (Real.cos μ • u + Real.sin μ • perp u) t := by
  rw [circleMap, circleMap, perp_cos_sin, Real.cos_add, Real.sin_add]
  module

/-- Injectivity of `circleMap` on any closed interval `[θ₁, θ₂]` of length `< 2π`. -/
lemma injOn_circleMap_short_Icc {c : Space 2} {a : ℝ} {u : Space 2} {θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hu : ‖u‖ = 1) (hlen : θ₂ - θ₁ < 2 * Real.pi) :
    InjOn (circleMap c a u) (Icc θ₁ θ₂) := by
  intro s₁ hs₁ s₂ hs₂ hEq
  let μ := (θ₁ + θ₂) / 2
  let φ := (θ₂ - θ₁) / 2
  have hφ : φ < Real.pi := by dsimp [φ]; linarith
  let u' := Real.cos μ • u + Real.sin μ • perp u
  have hu' : ‖u'‖ = 1 := norm_cos_sin_ortho hu μ
  have hEq' : circleMap c a u' (s₁ - μ) = circleMap c a u' (s₂ - μ) := by
    have h1 := circleMap_add c a u μ (s₁ - μ)
    have h2 := circleMap_add c a u μ (s₂ - μ)
    have hs1 : μ + (s₁ - μ) = s₁ := by ring
    have hs2 : μ + (s₂ - μ) = s₂ := by ring
    rw [hs1] at h1
    rw [hs2] at h2
    exact h1.symm.trans (hEq.trans h2)
  have hm1 : s₁ - μ ∈ Icc (-φ) φ := ⟨by dsimp [μ, φ]; linarith [hs₁.1],
    by dsimp [μ, φ]; linarith [hs₁.2]⟩
  have hm2 : s₂ - μ ∈ Icc (-φ) φ := ⟨by dsimp [μ, φ]; linarith [hs₂.1],
    by dsimp [μ, φ]; linarith [hs₂.2]⟩
  have hsub := injOn_circleMap_Icc ha hu' hφ hm1 hm2 hEq'
  linarith

/-- Homeomorphism from any closed interval `[θ₁, θ₂]` of length `< 2π` onto its circular arc image. -/
def circleMapHomeomorphIcc {c : Space 2} {a : ℝ} {u : Space 2} {θ₁ θ₂ : ℝ}
    (ha : 0 < a) (hu : ‖u‖ = 1) (hlen : θ₂ - θ₁ < 2 * Real.pi) :
    Icc θ₁ θ₂ ≃ₜ circleMap c a u '' Icc θ₁ θ₂ := by
  let e : Icc θ₁ θ₂ ≃ circleMap c a u '' Icc θ₁ θ₂ :=
    Equiv.Set.imageOfInjOn (circleMap c a u) (Icc θ₁ θ₂)
      (injOn_circleMap_short_Icc ha hu hlen)
  have hcont : Continuous e :=
    Continuous.subtype_mk ((continuous_circleMap c a u).comp continuous_subtypeVal) _
  haveI : CompactSpace (Icc θ₁ θ₂) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact hcont.homeoOfEquivCompactToT2

/-- Every nondegenerate circular arc admits a homeomorphism from `[0, 1]`
mapping `0` to `p` and `1` to `q`. The construction uses an affine angular parameter. -/
theorem IsCircularArc.exists_homeomorph_unitInterval {S : Set (Space 2)} {c : Space 2} {a : ℝ}
    {p q : Space 2} (h : IsCircularArc S c a p q) :
    ∃ e : Icc (0 : ℝ) 1 ≃ₜ S,
      (e ⟨0, by norm_num⟩ : Space 2) = p ∧
      (e ⟨1, by norm_num⟩ : Space 2) = q := by
  rcases h with ⟨-, u, φ, _hu, hφ0, _hφ1, hinj, hS, hp, hq⟩
  let f : ℝ → Space 2 := fun t => circleMap c a u ((2 * t - 1) * φ)
  have hf_inj : InjOn f (Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hm1 : (2 * t₁ - 1) * φ ∈ Icc (-φ) φ :=
      ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
    have hm2 : (2 * t₂ - 1) * φ ∈ Icc (-φ) φ :=
      ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
    have hmul := hinj hm1 hm2 hEq
    have hlin : 2 * t₁ - 1 = 2 * t₂ - 1 := mul_right_cancel₀ hφ0.ne' hmul
    linarith
  have hf_img : f '' Icc (0 : ℝ) 1 = S := by
    rw [← hS]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(2 * t - 1) * φ, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(θ / φ + 1) / 2, ?_, ?_⟩
      · have hdiv1 : -1 ≤ θ / φ := (le_div_iff₀ hφ0).mpr (by linarith [hθ.1])
        have hdiv2 : θ / φ ≤ 1 := (div_le_one hφ0).mpr hθ.2
        exact ⟨by linarith, by linarith⟩
      · dsimp [f]
        congr 1
        have hφ_ne : φ ≠ 0 := hφ0.ne'
        field_simp [hφ_ne]
        ring
  subst hf_img
  let eqv : Icc (0 : ℝ) 1 ≃ f '' Icc (0 : ℝ) 1 :=
    Equiv.Set.imageOfInjOn f (Icc (0 : ℝ) 1) hf_inj
  have hf_cont : Continuous f :=
    (continuous_circleMap c a u).comp (by fun_prop)
  have hcont : Continuous eqv :=
    Continuous.subtype_mk (hf_cont.comp continuous_subtypeVal) _
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨hcont.homeoOfEquivCompactToT2, ?_, ?_⟩
  · change f 0 = p
    dsimp [f]
    convert hp using 2
    ring
  · change f 1 = q
    dsimp [f]
    convert hq using 2
    ring

end CircleParam

section CircleIntersections

/-- Distance identity for a point `p` on `sphere c₁ r₁` relative to a centre `c₂`. -/
lemma dist_sq_of_mem_sphere {c₁ c₂ p : Space 2} {r₁ : ℝ}
    (hp : p ∈ sphere c₁ r₁) :
    dist p c₂ ^ 2 = r₁ ^ 2 + dist c₁ c₂ ^ 2 - 2 * inner ℝ (p - c₁) (c₂ - c₁) := by
  have hp' : dist p c₁ ^ 2 = r₁ ^ 2 := by rw [mem_sphere.mp hp]
  rw [space2_dist_sq] at hp' ⊢
  rw [space2_dist_sq c₁ c₂, space2_inner]
  simp at hp' ⊢
  linarith

/-- Two distinct circles in `Space 2` intersect in at most two points. -/
theorem sphere_inter_sphere_sub_pair {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (hne : c₁ ≠ c₂ ∨ r₁ ≠ r₂) :
    ∃ p q : Space 2, sphere c₁ r₁ ∩ sphere c₂ r₂ ⊆ {p, q} := by
  by_cases hc : c₁ = c₂
  · subst hc
    rcases hne with hcc | hrr
    · exact (hcc rfl).elim
    · refine ⟨c₁, c₁, ?_⟩
      rintro z ⟨hz1, hz2⟩
      rw [mem_sphere] at hz1 hz2
      exact (hrr (hz1.symm.trans hz2)).elim
  · by_cases hr₁ : r₁ ≤ 0
    · rcases lt_or_eq_of_le hr₁ with hneg | rfl
      · refine ⟨c₁, c₁, ?_⟩
        rintro z ⟨hz1, -⟩
        rw [mem_sphere] at hz1
        linarith [dist_nonneg (x := z) (y := c₁)]
      · refine ⟨c₁, c₁, ?_⟩
        rintro z ⟨hz1, -⟩
        simpa using hz1
    · have hr₁_pos : 0 < r₁ := lt_of_not_ge hr₁
      let d := dist c₁ c₂
      have hd : 0 < d := dist_pos.mpr hc
      let u : Space 2 := d⁻¹ • (c₂ - c₁)
      have hu : ‖u‖ = 1 := by
        have hnorm : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hnorm, inv_mul_cancel₀ hd.ne']
      have hc₂_sub : c₂ - c₁ = d • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hd.ne']
      let τ := (r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * r₁ * d)
      let s := Real.sqrt (1 - τ ^ 2)
      let p1 := c₁ + (r₁ * τ) • u + (r₁ * s) • perp u
      let p2 := c₁ + (r₁ * τ) • u + (r₁ * (-s)) • perp u
      refine ⟨p1, p2, ?_⟩
      rintro z ⟨hz1, hz2⟩
      have hdist2 : dist z c₂ ^ 2 = r₂ ^ 2 := by rw [mem_sphere.mp hz2]
      have hid := dist_sq_of_mem_sphere (c₂ := c₂) hz1
      rw [hdist2, hc₂_sub, inner_smul_right] at hid
      let α := inner ℝ (z - c₁) u / r₁
      let β := inner ℝ (z - c₁) (perp u) / r₁
      have hα_inner : inner ℝ (z - c₁) u = r₁ * α := by
        dsimp [α]; rw [mul_div_cancel₀ _ hr₁_pos.ne']
      have hβ_inner : inner ℝ (z - c₁) (perp u) = r₁ * β := by
        dsimp [β]; rw [mul_div_cancel₀ _ hr₁_pos.ne']
      have hα_eq : α = τ := by
        rw [hα_inner] at hid
        have h2rd : (2 * r₁ * d) ≠ 0 := by positivity
        apply mul_left_cancel₀ h2rd
        calc (2 * r₁ * d) * α = r₁ ^ 2 + d ^ 2 - r₂ ^ 2 := by linarith
          _ = (2 * r₁ * d) * τ := by dsimp [τ]; rw [mul_div_cancel₀ _ h2rd]
      have hdecomp : z - c₁ = (r₁ * α) • u + (r₁ * β) • perp u := by
        rw [← hα_inner, ← hβ_inner]
        exact ortho_decomp hu (z - c₁)
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        have hsq : ‖z - c₁‖ ^ 2 = r₁ ^ 2 := by
          rw [← dist_eq_norm, mem_sphere.mp hz1]
        rw [hdecomp, norm_sq_ortho hu] at hsq
        have : r₁ ^ 2 * (α ^ 2 + β ^ 2) = r₁ ^ 2 * 1 := by linarith
        exact mul_left_cancel₀ (pow_ne_zero 2 hr₁_pos.ne') this
      have hβ_sq : β ^ 2 = s ^ 2 := by
        have h1 : 0 ≤ 1 - τ ^ 2 := by rw [← hα_eq]; linarith [sq_nonneg β]
        dsimp [s]
        rw [Real.sq_sqrt h1, ← hα_eq]
        linarith
      have hz_eq : z = c₁ + (r₁ * τ) • u + (r₁ * β) • perp u := by
        rw [← hα_eq, add_assoc, ← hdecomp, add_sub_cancel]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq with hβs | hβs
      · rw [hβs] at hz_eq
        exact Or.inl hz_eq
      · rw [hβs] at hz_eq
        exact Or.inr hz_eq

theorem finite_sphere_inter_sphere {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (hne : c₁ ≠ c₂ ∨ r₁ ≠ r₂) :
    (sphere c₁ r₁ ∩ sphere c₂ r₂).Finite := by
  rcases sphere_inter_sphere_sub_pair hne with ⟨p, q, hsub⟩
  exact (Set.toFinite ({p, q} : Set (Space 2))).subset hsub

/-- Exact arc parametrization when two circles cross (`|r₁ - dist c₁ c₂| < r₂ < r₁ + dist c₁ c₂`). -/
theorem sphere_inter_closedBall_arc_of_crossing {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) (hc : c₁ ≠ c₂)
    (hdiff : |r₁ - dist c₁ c₂| < r₂) (hsum : r₂ < r₁ + dist c₁ c₂) :
    let d := dist c₁ c₂
    let u := d⁻¹ • (c₂ - c₁)
    let φ := Real.arccos ((r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * r₁ * d))
    ‖u‖ = 1 ∧ 0 < φ ∧ φ < Real.pi ∧
      InjOn (circleMap c₁ r₁ u) (Icc (-φ) φ) ∧
      circleMap c₁ r₁ u '' Icc (-φ) φ = sphere c₁ r₁ ∩ closedBall c₂ r₂ ∧
      circleMap c₁ r₁ u '' Ioo (-φ) φ = sphere c₁ r₁ ∩ ball c₂ r₂ ∧
      ({circleMap c₁ r₁ u (-φ), circleMap c₁ r₁ u φ} : Set (Space 2)) =
        sphere c₁ r₁ ∩ sphere c₂ r₂ ∧
      circleMap c₁ r₁ u (-φ) ≠ circleMap c₁ r₁ u φ := by
  intro d u φ
  have hd : 0 < d := dist_pos.mpr hc
  have hu : ‖u‖ = 1 := by
    have hnorm : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hnorm, inv_mul_cancel₀ hd.ne']
  have hc₂_sub : c₂ - c₁ = d • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hd.ne']
  let τ := (r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * r₁ * d)
  have h2rd : 0 < 2 * r₁ * d := by positivity
  have hdiff_sq : (r₁ - d) ^ 2 < r₂ ^ 2 := by
    have hdiff' : |r₁ - d| < r₂ := hdiff
    rcases abs_lt.mp hdiff' with ⟨h1, h2⟩
    nlinarith
  have hsum_sq : r₂ ^ 2 < (r₁ + d) ^ 2 := by
    nlinarith
  have hτ_lt : τ < 1 := by
    rw [div_lt_one h2rd]
    linarith
  have hτ_gt : -1 < τ := by
    rw [lt_div_iff₀ h2rd]
    linarith
  have hφ_pos : 0 < φ := Real.arccos_pos.mpr hτ_lt
  have hφ_lt : φ < Real.pi := Real.arccos_lt_pi.mpr hτ_gt
  have hcosφ : Real.cos φ = τ := Real.cos_arccos hτ_gt.le hτ_lt.le
  have hinj : InjOn (circleMap c₁ r₁ u) (Icc (-φ) φ) :=
    injOn_circleMap_Icc hr₁ hu hφ_lt
  have hdist_param : ∀ θ : ℝ,
      dist (circleMap c₁ r₁ u θ) c₂ ^ 2 = r₁ ^ 2 + d ^ 2 - 2 * r₁ * d * Real.cos θ := by
    intro θ
    have hmem := circleMap_mem_sphere (c := c₁) hr₁.le hu θ
    have hid := dist_sq_of_mem_sphere (c₂ := c₂) hmem
    rw [hc₂_sub, circleMap, add_sub_cancel_left, real_inner_smul_left, inner_smul_right,
      inner_ortho_left hu] at hid
    have hd_def : dist c₁ c₂ = d := rfl
    rw [hd_def] at hid
    dsimp only [circleMap]
    linarith
  have htau_rel : ∀ α : ℝ,
      r₁ ^ 2 + d ^ 2 - 2 * r₁ * d * α - r₂ ^ 2 = 2 * r₁ * d * (τ - α) := by
    intro α
    have hmul : 2 * r₁ * d * τ = r₁ ^ 2 + d ^ 2 - r₂ ^ 2 :=
      mul_div_cancel₀ _ h2rd.ne'
    linarith
  have hextract : ∀ p ∈ sphere c₁ r₁, ∃ θ ∈ Icc (-Real.pi) Real.pi,
      circleMap c₁ r₁ u θ = p ∧ Real.cos θ = inner ℝ (p - c₁) u / r₁ := by
    intro p hp
    rcases (surj_circleMap_Icc hr₁.le hu).symm.subset hp with ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, rfl, ?_⟩
    rw [circleMap, add_sub_cancel_left, real_inner_smul_left, inner_ortho_left hu,
      mul_div_cancel_left₀ _ hr₁.ne']
  have hIcc : circleMap c₁ r₁ u '' Icc (-φ) φ = sphere c₁ r₁ ∩ closedBall c₂ r₂ := by
    ext p
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨circleMap_mem_sphere hr₁.le hu θ, ?_⟩
      rw [mem_closedBall]
      have habs : |θ| ≤ φ := abs_le.mpr hθ
      have hcos_ge : τ ≤ Real.cos θ := by
        rw [← hcosφ, ← Real.cos_abs θ]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith⟩
          ⟨hφ_pos.le, hφ_lt.le⟩ habs
      have hsq_le : dist (circleMap c₁ r₁ u θ) c₂ ^ 2 ≤ r₂ ^ 2 := by
        have := htau_rel (Real.cos θ)
        rw [hdist_param]
        nlinarith
      nlinarith [dist_nonneg (x := circleMap c₁ r₁ u θ) (y := c₂)]
    · rintro ⟨hp1, hp2⟩
      rw [mem_closedBall] at hp2
      rcases hextract p hp1 with ⟨θ, hθ, rfl, -⟩
      have hsq_le : dist (circleMap c₁ r₁ u θ) c₂ ^ 2 ≤ r₂ ^ 2 := by
        nlinarith [dist_nonneg (x := circleMap c₁ r₁ u θ) (y := c₂)]
      have hcos_ge : τ ≤ Real.cos θ := by
        have := htau_rel (Real.cos θ)
        rw [hdist_param] at hsq_le
        nlinarith
      have habs_le : |θ| ≤ φ := by
        have h1 : Real.arccos (Real.cos |θ|) ≤ Real.arccos τ := by
          rw [Real.cos_abs]
          exact Real.arccos_le_arccos hcos_ge
        rwa [Real.arccos_cos (abs_nonneg θ) (abs_le.mpr hθ)] at h1
      exact ⟨θ, abs_le.mp habs_le, rfl⟩
  have hIoo : circleMap c₁ r₁ u '' Ioo (-φ) φ = sphere c₁ r₁ ∩ ball c₂ r₂ := by
    ext p
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨circleMap_mem_sphere hr₁.le hu θ, ?_⟩
      rw [mem_ball]
      have habs : |θ| < φ := abs_lt.mpr hθ
      have hcos_gt : τ < Real.cos θ := by
        rw [← hcosφ, ← Real.cos_abs θ]
        exact Real.strictAntiOn_cos ⟨abs_nonneg θ, by linarith⟩ ⟨hφ_pos.le, hφ_lt.le⟩ habs
      have hsq_lt : dist (circleMap c₁ r₁ u θ) c₂ ^ 2 < r₂ ^ 2 := by
        have := htau_rel (Real.cos θ)
        rw [hdist_param]
        nlinarith
      nlinarith [dist_nonneg (x := circleMap c₁ r₁ u θ) (y := c₂)]
    · rintro ⟨hp1, hp2⟩
      rw [mem_ball] at hp2
      rcases hextract p hp1 with ⟨θ, hθ, rfl, -⟩
      have hsq_lt : dist (circleMap c₁ r₁ u θ) c₂ ^ 2 < r₂ ^ 2 := by
        nlinarith [dist_nonneg (x := circleMap c₁ r₁ u θ) (y := c₂)]
      have hcos_gt : τ < Real.cos θ := by
        have := htau_rel (Real.cos θ)
        rw [hdist_param] at hsq_lt
        nlinarith
      have habs_lt : |θ| < φ := by
        by_contra hnot
        have hnot' : φ ≤ |θ| := le_of_not_gt hnot
        have hle := Real.strictAntiOn_cos.antitoneOn ⟨hφ_pos.le, hφ_lt.le⟩
          ⟨abs_nonneg θ, abs_le.mpr hθ⟩ hnot'
        rw [Real.cos_abs, hcosφ] at hle
        linarith
      exact ⟨θ, abs_lt.mp habs_lt, rfl⟩
  have hEnds : ({circleMap c₁ r₁ u (-φ), circleMap c₁ r₁ u φ} : Set (Space 2)) =
      sphere c₁ r₁ ∩ sphere c₂ r₂ := by
    ext p
    constructor
    · intro hp
      rcases hp with rfl | rfl
      · refine ⟨circleMap_mem_sphere hr₁.le hu (-φ), ?_⟩
        rw [mem_sphere]
        have hsq : dist (circleMap c₁ r₁ u (-φ)) c₂ ^ 2 = r₂ ^ 2 := by
          have := htau_rel (Real.cos (-φ))
          rw [hdist_param, Real.cos_neg, hcosφ] at *
          linarith
        nlinarith [dist_nonneg (x := circleMap c₁ r₁ u (-φ)) (y := c₂)]
      · refine ⟨circleMap_mem_sphere hr₁.le hu φ, ?_⟩
        rw [mem_sphere]
        have hsq : dist (circleMap c₁ r₁ u φ) c₂ ^ 2 = r₂ ^ 2 := by
          have := htau_rel (Real.cos φ)
          rw [hdist_param, hcosφ] at *
          linarith
        nlinarith [dist_nonneg (x := circleMap c₁ r₁ u φ) (y := c₂)]
    · rintro ⟨hp1, hp2⟩
      rw [mem_sphere] at hp2
      rcases hextract p hp1 with ⟨θ, hθ, rfl, -⟩
      have hsq_eq : dist (circleMap c₁ r₁ u θ) c₂ ^ 2 = r₂ ^ 2 := by rw [hp2]
      have hcos_eq : Real.cos θ = τ := by
        have := htau_rel (Real.cos θ)
        rw [hdist_param] at hsq_eq
        nlinarith
      have habs_eq : |θ| = φ := by
        rw [← Real.arccos_cos (abs_nonneg θ) (abs_le.mpr hθ), Real.cos_abs, hcos_eq]
      rcases eq_or_eq_neg_of_abs_eq habs_eq with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
  have hNe : circleMap c₁ r₁ u (-φ) ≠ circleMap c₁ r₁ u φ := by
    intro hEq
    have := hinj ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ hEq
    linarith
  exact ⟨hu, hφ_pos, hφ_lt, hinj, hIcc, hIoo, hEnds, hNe⟩

/-- Tangency classification when `|r₁ - dist c₁ c₂| = r₂`. -/
lemma sphere_inter_closedBall_singleton_of_tangent {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂) (hc : c₁ ≠ c₂) (hdiff_eq : |r₁ - dist c₁ c₂| = r₂) :
    let d := dist c₁ c₂
    let p := c₁ + r₁ • (d⁻¹ • (c₂ - c₁))
    sphere c₁ r₁ ∩ closedBall c₂ r₂ = {p} ∧
    sphere c₁ r₁ ∩ sphere c₂ r₂ = {p} ∧
    sphere c₁ r₁ ∩ ball c₂ r₂ = ∅ := by
  intro d p
  have hd : 0 < d := dist_pos.mpr hc
  let u : Space 2 := d⁻¹ • (c₂ - c₁)
  have hu : ‖u‖ = 1 := by
    have hnorm : ‖c₂ - c₁‖ = d := by rw [← dist_eq_norm, dist_comm]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), hnorm, inv_mul_cancel₀ hd.ne']
  have hc₂_sub : c₂ - c₁ = d • u := by
    simp [u, smul_smul, mul_inv_cancel₀ hd.ne']
  have hp_mem1 : p ∈ sphere c₁ r₁ := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
      Real.norm_of_nonneg hr₁.le]
  have hp_mem2 : p ∈ sphere c₂ r₂ := by
    rw [mem_sphere]
    have hid := dist_sq_of_mem_sphere (c₂ := c₂) hp_mem1
    rw [hc₂_sub, show p - c₁ = r₁ • u from add_sub_cancel_left _ _, real_inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, hu] at hid
    have hd_def : dist c₁ c₂ = d := rfl
    rw [hd_def] at hid
    have hr2_sq : r₂ ^ 2 = (r₁ - d) ^ 2 := by rw [← hdiff_eq, sq_abs]
    have hsq : dist p c₂ ^ 2 = r₂ ^ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := c₂)]
  have hsub_cb : sphere c₁ r₁ ∩ closedBall c₂ r₂ ⊆ {p} := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_singleton_iff]
    have hid := dist_sq_of_mem_sphere (c₂ := c₂) hz1
    rw [hc₂_sub, inner_smul_right] at hid
    have hd_def : dist c₁ c₂ = d := rfl
    rw [hd_def] at hid
    have hz2_sq : dist z c₂ ^ 2 ≤ r₂ ^ 2 := by
      rw [mem_closedBall] at hz2
      nlinarith [dist_nonneg (x := z) (y := c₂)]
    have hr2_sq : r₂ ^ 2 = (r₁ - d) ^ 2 := by rw [← hdiff_eq, sq_abs]
    have hinner_ge : r₁ ≤ inner ℝ (z - c₁) u := by nlinarith
    have hdecomp := ortho_decomp hu (z - c₁)
    have hnorm_sq : ‖z - c₁‖ ^ 2 = r₁ ^ 2 := by
      rw [← dist_eq_norm, mem_sphere.mp hz1]
    rw [hdecomp, norm_sq_ortho hu] at hnorm_sq
    have hinner_eq : inner ℝ (z - c₁) u = r₁ := by
      nlinarith [sq_nonneg (inner ℝ (z - c₁) (perp u))]
    have hperp_eq : inner ℝ (z - c₁) (perp u) = 0 := by
      nlinarith [sq_nonneg (inner ℝ (z - c₁) (perp u))]
    rw [hinner_eq, hperp_eq, zero_smul, add_zero] at hdecomp
    calc z = c₁ + (z - c₁) := by abel
      _ = c₁ + r₁ • u := by rw [hdecomp]
  have hcb_eq : sphere c₁ r₁ ∩ closedBall c₂ r₂ = {p} := by
    apply Subset.antisymm hsub_cb
    rw [singleton_subset_iff]
    exact ⟨hp_mem1, sphere_subset_closedBall hp_mem2⟩
  have hsp_eq : sphere c₁ r₁ ∩ sphere c₂ r₂ = {p} := by
    apply Subset.antisymm
    · exact (inter_subset_inter_right _ sphere_subset_closedBall).trans hsub_cb
    · rw [singleton_subset_iff]
      exact ⟨hp_mem1, hp_mem2⟩
  have hball_eq : sphere c₁ r₁ ∩ ball c₂ r₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hz2⟩
    have hz_eq : z = p := mem_singleton_iff.mp (hsub_cb ⟨hz1, ball_subset_closedBall hz2⟩)
    subst hz_eq
    exact (ne_of_lt (mem_ball.mp hz2)) (mem_sphere.mp hp_mem2)
  exact ⟨hcb_eq, hsp_eq, hball_eq⟩

/-- Every nonempty intersection of a circle and a closed disc in `Space 2` is path-connected. -/
theorem isPathConnected_sphere_inter_closedBall {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (h : (sphere c₁ r₁ ∩ closedBall c₂ r₂).Nonempty) :
    IsPathConnected (sphere c₁ r₁ ∩ closedBall c₂ r₂) := by
  rcases h with ⟨p₀, hp₀1, hp₀2⟩
  have hr₁ : 0 ≤ r₁ := by
    rw [mem_sphere] at hp₀1
    linarith [dist_nonneg (x := p₀) (y := c₁)]
  have hr₂ : 0 ≤ r₂ := by
    rw [mem_closedBall] at hp₀2
    linarith [dist_nonneg (x := p₀) (y := c₂)]
  rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
  · have hsub : sphere c₁ 0 ∩ closedBall c₂ r₂ = {c₁} := by
      ext z
      simp only [mem_inter_iff, mem_sphere, dist_eq_zero, mem_closedBall, mem_singleton_iff]
      refine ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩
      have hp₀c : p₀ = c₁ := by simpa [mem_sphere] using hp₀1
      rw [hz, ← hp₀c]
      exact mem_closedBall.mp hp₀2
    rw [hsub]
    exact isPathConnected_singleton c₁
  · by_cases hc : c₁ = c₂
    · subst hc
      have hr12 : r₁ ≤ r₂ := by
        rw [mem_sphere] at hp₀1
        rw [mem_closedBall] at hp₀2
        linarith
      have hsub : sphere c₁ r₁ ∩ closedBall c₁ r₂ = sphere c₁ r₁ :=
        inter_eq_left.mpr (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr12))
      rw [hsub]
      exact isPathConnected_sphere_space2 c₁ hr₁_pos.le
    · let d := dist c₁ c₂
      by_cases hsum : r₁ + d ≤ r₂
      · have hsub : sphere c₁ r₁ ∩ closedBall c₂ r₂ = sphere c₁ r₁ := by
          apply inter_eq_left.mpr
          intro z hz
          rw [mem_sphere] at hz
          rw [mem_closedBall]
          linarith [dist_triangle z c₁ c₂]
        rw [hsub]
        exact isPathConnected_sphere_space2 c₁ hr₁_pos.le
      · have hsum_gt : r₂ < r₁ + d := lt_of_not_ge hsum
        have hdiff_le : |r₁ - d| ≤ r₂ := by
          have h1 : r₁ - d ≤ r₂ := by
            have := dist_triangle p₀ c₂ c₁
            rw [mem_sphere] at hp₀1
            rw [mem_closedBall] at hp₀2
            rw [dist_comm c₂ c₁] at this
            linarith
          have h2 : d - r₁ ≤ r₂ := by
            have := dist_triangle c₁ p₀ c₂
            rw [mem_sphere, dist_comm] at hp₀1
            rw [mem_closedBall] at hp₀2
            linarith
          exact abs_sub_le_iff.mpr ⟨h1, h2⟩
        rcases eq_or_lt_of_le hdiff_le with hdiff_eq | hdiff_lt
        · rcases sphere_inter_closedBall_singleton_of_tangent hr₁_pos hr₂ hc hdiff_eq with
            ⟨hcb_eq, -, -⟩
          rw [hcb_eq]
          exact isPathConnected_singleton _
        · rcases sphere_inter_closedBall_arc_of_crossing hr₁_pos hr₂ hc hdiff_lt hsum_gt with
            ⟨-, hφ0, -, -, hIcc, -, -, -⟩
          rw [← hIcc]
          have hI : IsPathConnected (Icc (-Real.arccos ((r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * r₁ * d)))
              (Real.arccos ((r₁ ^ 2 + d ^ 2 - r₂ ^ 2) / (2 * r₁ * d)))) :=
            (convex_Icc _ _).isPathConnected ⟨0, by linarith, by linarith⟩
          exact hI.image (continuous_circleMap c₁ r₁ (d⁻¹ • (c₂ - c₁)))

theorem isConnected_sphere_inter_closedBall {c₁ c₂ : Space 2} {r₁ r₂ : ℝ}
    (h : (sphere c₁ r₁ ∩ closedBall c₂ r₂).Nonempty) :
    IsConnected (sphere c₁ r₁ ∩ closedBall c₂ r₂) :=
  (isPathConnected_sphere_inter_closedBall h).isConnected

end CircleIntersections

section OneDiscInReferenceDisc

/-!
### Lemma 6.2(i) and (iii) for a single small disc against `D = closedBall 0 r`
-/

/-- Lemma 6.2(i): If `0 < a < r` and `closedBall 0 r ∩ ball x a` is nonempty, then
`C = closedBall 0 r ∩ sphere x a` is either the full circle `sphere x a` (when
`closedBall x a ⊆ closedBall 0 r`) or a nondegenerate circular arc on `sphere x a` whose two
distinct endpoints are `sphere 0 r ∩ sphere x a` and whose open interior is `ball 0 r ∩ sphere x a`. -/
theorem disc_inter_sphere_circle_or_arc {r a : ℝ} {x : Space 2}
    (ha : 0 < a) (har : a < r)
    (hne : (closedBall (0 : Space 2) r ∩ ball x a).Nonempty) :
    (closedBall x a ⊆ closedBall (0 : Space 2) r ∧
      closedBall (0 : Space 2) r ∩ sphere x a = sphere x a) ∨
    (∃ p q : Space 2,
      ({p, q} : Set (Space 2)) = sphere (0 : Space 2) r ∩ sphere x a ∧
      IsCircularArc (closedBall (0 : Space 2) r ∩ sphere x a) x a p q ∧
      ∃ u : Space 2, ∃ φ : ℝ, ‖u‖ = 1 ∧ 0 < φ ∧ φ < Real.pi ∧
        InjOn (circleMap x a u) (Icc (-φ) φ) ∧
        circleMap x a u '' Icc (-φ) φ = closedBall (0 : Space 2) r ∩ sphere x a ∧
        circleMap x a u '' Ioo (-φ) φ = ball (0 : Space 2) r ∩ sphere x a ∧
        circleMap x a u (-φ) = p ∧ circleMap x a u φ = q) := by
  have hr : 0 < r := lt_trans ha har
  by_cases hsub : dist x (0 : Space 2) + a ≤ r
  · left
    have hcb : closedBall x a ⊆ closedBall (0 : Space 2) r := by
      intro z hz
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z x (0 : Space 2)]
    exact ⟨hcb, inter_eq_right.mpr (sphere_subset_closedBall.trans hcb)⟩
  · right
    have hsum : r < a + dist x (0 : Space 2) := by linarith
    have hx_ne : x ≠ (0 : Space 2) := by
      intro h0
      rw [h0, dist_self] at hsum
      linarith
    rcases hne with ⟨z₀, hz₀D, hz₀x⟩
    rw [mem_closedBall] at hz₀D
    rw [mem_ball] at hz₀x
    have hdx_lt : dist x (0 : Space 2) < r + a := by
      have := dist_triangle x z₀ (0 : Space 2)
      rw [dist_comm x z₀] at this
      linarith
    have hdiff : |a - dist x (0 : Space 2)| < r := by
      rw [abs_lt]
      refine ⟨by linarith, by linarith [dist_nonneg (x := x) (y := (0 : Space 2))]⟩
    have harc := sphere_inter_closedBall_arc_of_crossing ha hr.le hx_ne hdiff hsum
    rcases harc with ⟨hu, hφ0, hφ1, hinj, hIcc, hIoo, hEnds, hNe⟩
    let d := dist x (0 : Space 2)
    let u := d⁻¹ • ((0 : Space 2) - x)
    let φ := Real.arccos ((a ^ 2 + d ^ 2 - r ^ 2) / (2 * a * d))
    refine ⟨circleMap x a u (-φ), circleMap x a u φ, ?_, ?_, ?_⟩
    · rw [inter_comm (sphere (0 : Space 2) r)]
      exact hEnds
    · refine ⟨hNe, u, φ, hu, hφ0, hφ1, hinj, ?_, rfl, rfl⟩
      rw [inter_comm (closedBall (0 : Space 2) r)]
      exact hIcc
    · refine ⟨u, φ, hu, hφ0, hφ1, hinj, ?_, ?_, rfl, rfl⟩
      · rw [inter_comm (closedBall (0 : Space 2) r)]
        exact hIcc
      · rw [inter_comm (ball (0 : Space 2) r)]
        exact hIoo

theorem disc_inter_sphere_nonempty {r a : ℝ} {x : Space 2}
    (ha : 0 < a) (har : a < r)
    (hne : (closedBall (0 : Space 2) r ∩ ball x a).Nonempty) :
    (closedBall (0 : Space 2) r ∩ sphere x a).Nonempty := by
  rcases disc_inter_sphere_circle_or_arc ha har hne with ⟨-, hEq⟩ | ⟨p, q, -, harc, -⟩
  · rw [hEq]
    exact (isConnected_sphere_space2 x ha.le).nonempty
  · exact harc.nonempty

theorem isPathConnected_disc_inter_sphere {r a : ℝ} {x : Space 2}
    (ha : 0 < a) (har : a < r)
    (hne : (closedBall (0 : Space 2) r ∩ ball x a).Nonempty) :
    IsPathConnected (closedBall (0 : Space 2) r ∩ sphere x a) := by
  rw [inter_comm]
  apply isPathConnected_sphere_inter_closedBall
  rw [inter_comm]
  exact disc_inter_sphere_nonempty ha har hne

theorem isConnected_disc_inter_sphere {r a : ℝ} {x : Space 2}
    (ha : 0 < a) (har : a < r)
    (hne : (closedBall (0 : Space 2) r ∩ ball x a).Nonempty) :
    IsConnected (closedBall (0 : Space 2) r ∩ sphere x a) :=
  (isPathConnected_disc_inter_sphere ha har hne).isConnected

theorem isCompact_disc_inter_sphere (r a : ℝ) (x : Space 2) :
    IsCompact (closedBall (0 : Space 2) r ∩ sphere x a) :=
  (isCompact_closedBall (0 : Space 2) r).inter_right isClosed_sphere

theorem diam_disc_inter_sphere_le {r a : ℝ} (ha : 0 ≤ a) (x : Space 2) :
    Metric.diam (closedBall (0 : Space 2) r ∩ sphere x a) ≤ 2 * a := by
  calc Metric.diam (closedBall (0 : Space 2) r ∩ sphere x a)
      ≤ Metric.diam (closedBall x a) :=
        Metric.diam_mono (inter_subset_right.trans sphere_subset_closedBall)
          isBounded_closedBall
    _ ≤ 2 * a := Metric.diam_closedBall ha

/-- Combined topological and metric properties of `closedBall 0 r ∩ sphere x a` used in
Step 7 of Proposition 6.3. -/
theorem disc_inter_sphere_properties {r a : ℝ} {x : Space 2}
    (ha : 0 < a) (har : a < r)
    (hne : (closedBall (0 : Space 2) r ∩ ball x a).Nonempty) :
    (closedBall (0 : Space 2) r ∩ sphere x a).Nonempty ∧
    IsCompact (closedBall (0 : Space 2) r ∩ sphere x a) ∧
    IsPathConnected (closedBall (0 : Space 2) r ∩ sphere x a) ∧
    IsConnected (closedBall (0 : Space 2) r ∩ sphere x a) ∧
    Metric.diam (closedBall (0 : Space 2) r ∩ sphere x a) ≤ 2 * a :=
  ⟨disc_inter_sphere_nonempty ha har hne,
    isCompact_disc_inter_sphere r a x,
    isPathConnected_disc_inter_sphere ha har hne,
    isConnected_disc_inter_sphere ha har hne,
    diam_disc_inter_sphere_le ha.le x⟩

/-- Lemma 6.2(iii): If `0 < b < r` and `sphere 0 r ∩ closedBall y b` is nonempty, then
`sphere 0 r ∩ closedBall y b` is either a single point lying in
`C_k = closedBall 0 r ∩ sphere y b` or a nondegenerate circular arc on `sphere 0 r` of length
`2 * r * φ ≤ 4 * b` whose two distinct endpoints lie in `C_k` (and equal `sphere 0 r ∩ sphere y b`). -/
theorem boundary_inter_closedBall_point_or_arc {r b : ℝ} {y : Space 2}
    (hb : 0 < b) (hbr : b < r)
    (hne : (sphere (0 : Space 2) r ∩ closedBall y b).Nonempty) :
    (∃ p ∈ closedBall (0 : Space 2) r ∩ sphere y b,
      sphere (0 : Space 2) r ∩ closedBall y b = {p} ∧
      sphere (0 : Space 2) r ∩ sphere y b = {p} ∧
      sphere (0 : Space 2) r ∩ ball y b = ∅) ∨
    (∃ p ∈ closedBall (0 : Space 2) r ∩ sphere y b,
      ∃ q ∈ closedBall (0 : Space 2) r ∩ sphere y b,
        ({p, q} : Set (Space 2)) = sphere (0 : Space 2) r ∩ sphere y b ∧
        IsCircularArc (sphere (0 : Space 2) r ∩ closedBall y b) (0 : Space 2) r p q ∧
        ∃ u : Space 2, ∃ φ : ℝ, ‖u‖ = 1 ∧ 0 < φ ∧ φ < Real.pi / 2 ∧
          2 * r * φ ≤ 4 * b ∧
          InjOn (circleMap (0 : Space 2) r u) (Icc (-φ) φ) ∧
          circleMap (0 : Space 2) r u '' Icc (-φ) φ = sphere (0 : Space 2) r ∩ closedBall y b ∧
          circleMap (0 : Space 2) r u '' Ioo (-φ) φ = sphere (0 : Space 2) r ∩ ball y b ∧
          circleMap (0 : Space 2) r u (-φ) = p ∧
          circleMap (0 : Space 2) r u φ = q) := by
  have hr : 0 < r := lt_trans hb hbr
  rcases hne with ⟨z₀, hz₀s, hz₀y⟩
  have hy_ne : (0 : Space 2) ≠ y := by
    intro h0
    rw [← h0, mem_closedBall] at hz₀y
    rw [mem_sphere] at hz₀s
    linarith
  let d := dist (0 : Space 2) y
  have hd : 0 < d := dist_pos.mpr hy_ne
  have hsum : b < r + d := by linarith
  have hdiff_le : |r - d| ≤ b := by
    have h1 : r - d ≤ b := by
      have := dist_triangle z₀ y (0 : Space 2)
      rw [mem_sphere] at hz₀s
      rw [mem_closedBall] at hz₀y
      rw [dist_comm y (0 : Space 2)] at this
      linarith
    have h2 : d - r ≤ b := by
      have := dist_triangle (0 : Space 2) z₀ y
      rw [mem_sphere, dist_comm] at hz₀s
      rw [mem_closedBall] at hz₀y
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  rcases eq_or_lt_of_le hdiff_le with hdiff_eq | hdiff_lt
  · left
    rcases sphere_inter_closedBall_singleton_of_tangent hr hb.le hy_ne hdiff_eq with
      ⟨hcb_eq, hsp_eq, hball_eq⟩
    let p := (0 : Space 2) + r • (d⁻¹ • (y - (0 : Space 2)))
    have hp_sp : p ∈ sphere (0 : Space 2) r ∩ sphere y b := by
      rw [hsp_eq]; exact mem_singleton p
    exact ⟨p, ⟨sphere_subset_closedBall hp_sp.1, hp_sp.2⟩, hcb_eq, hsp_eq, hball_eq⟩
  · right
    have harc := sphere_inter_closedBall_arc_of_crossing hr hb.le hy_ne hdiff_lt hsum
    rcases harc with ⟨hu, hφ0, hφ1, hinj, hIcc, hIoo, hEnds, hNe⟩
    let u := d⁻¹ • (y - (0 : Space 2))
    let τ := (r ^ 2 + d ^ 2 - b ^ 2) / (2 * r * d)
    let φ := Real.arccos τ
    let p := circleMap (0 : Space 2) r u (-φ)
    let q := circleMap (0 : Space 2) r u φ
    have hp_sp : p ∈ sphere (0 : Space 2) r ∩ sphere y b := by
      rw [← hEnds]; exact Or.inl rfl
    have hq_sp : q ∈ sphere (0 : Space 2) r ∩ sphere y b := by
      rw [← hEnds]; exact Or.inr rfl
    have hτ_pos : 0 < τ := by
      have hnum : 0 < r ^ 2 + d ^ 2 - b ^ 2 := by nlinarith
      have hden : 0 < 2 * r * d := by positivity
      exact div_pos hnum hden
    have hτ_lt : τ < 1 := Real.arccos_pos.mp hφ0
    have hφ_lt_half : φ < Real.pi / 2 := by
      by_contra hge
      have hle : Real.pi / 2 ≤ φ := le_of_not_gt hge
      have hcos_le : Real.cos φ ≤ Real.cos (Real.pi / 2) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨hφ0.le, hφ1.le⟩ hle
      rw [Real.cos_pi_div_two, Real.cos_arccos (by linarith) hτ_lt.le] at hcos_le
      linarith
    have hlen : 2 * r * φ ≤ 4 * b := by
      have hchord : dist p q ≤ 2 * b := by
        calc dist p q ≤ dist p y + dist y q := dist_triangle p y q
          _ = b + b := by rw [mem_sphere.mp hp_sp.2, dist_comm y q, mem_sphere.mp hq_sp.2]
          _ = 2 * b := by ring
      rw [dist_circleMap_neg_self hr.le hu hφ0.le hφ1.le] at hchord
      have hjordan : 2 / Real.pi * φ ≤ Real.sin φ :=
        Real.mul_le_sin hφ0.le hφ_lt_half.le
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      have hhalf_le : φ / 2 ≤ 2 / Real.pi * φ := by
        have h1 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
          rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
          linarith
        nlinarith
      nlinarith
    refine ⟨p, ⟨sphere_subset_closedBall hp_sp.1, hp_sp.2⟩,
      q, ⟨sphere_subset_closedBall hq_sp.1, hq_sp.2⟩, hEnds,
      ⟨hNe, u, φ, hu, hφ0, hφ1, hinj, hIcc, rfl, rfl⟩,
      u, φ, hu, hφ0, hφ_lt_half, hlen, hinj, hIcc, hIoo, rfl, rfl⟩

theorem isPathConnected_boundary_inter_closedBall {r b : ℝ} {y : Space 2}
    (hne : (sphere (0 : Space 2) r ∩ closedBall y b).Nonempty) :
    IsPathConnected (sphere (0 : Space 2) r ∩ closedBall y b) :=
  isPathConnected_sphere_inter_closedBall hne

theorem isConnected_boundary_inter_closedBall {r b : ℝ} {y : Space 2}
    (hne : (sphere (0 : Space 2) r ∩ closedBall y b).Nonempty) :
    IsConnected (sphere (0 : Space 2) r ∩ closedBall y b) :=
  isConnected_sphere_inter_closedBall hne

theorem boundary_inter_closedBall_meets_disc_inter_sphere {r b : ℝ} {y : Space 2}
    (hb : 0 < b) (hbr : b < r)
    (hne : (sphere (0 : Space 2) r ∩ closedBall y b).Nonempty) :
    ((sphere (0 : Space 2) r ∩ closedBall y b) ∩
      (closedBall (0 : Space 2) r ∩ sphere y b)).Nonempty := by
  rcases boundary_inter_closedBall_point_or_arc hb hbr hne with
    ⟨p, hpCk, hEq, -, -⟩ | ⟨p, hpCk, _q, _hqCk, _hEnds, harc, -⟩
  · refine ⟨p, ?_, hpCk⟩
    rw [hEq]
    exact mem_singleton p
  · exact ⟨p, (IsCircularArc.endpoints_mem harc).1, hpCk⟩

/-- If `sphere 0 r` meets the open disc `ball y b` (with `0 < b < r`), then
`sphere 0 r ∩ closedBall y b` is strictly a nondegenerate circular arc on `sphere 0 r`
of length at most `4 * b` with distinct endpoints in `C_k = closedBall 0 r ∩ sphere y b`. -/
theorem boundary_inter_closedBall_arc_of_inter_ball_nonempty {r b : ℝ} {y : Space 2}
    (hb : 0 < b) (hbr : b < r)
    (hne : (sphere (0 : Space 2) r ∩ ball y b).Nonempty) :
    ∃ p ∈ closedBall (0 : Space 2) r ∩ sphere y b,
      ∃ q ∈ closedBall (0 : Space 2) r ∩ sphere y b,
        ({p, q} : Set (Space 2)) = sphere (0 : Space 2) r ∩ sphere y b ∧
        IsCircularArc (sphere (0 : Space 2) r ∩ closedBall y b) (0 : Space 2) r p q ∧
        ∃ u : Space 2, ∃ φ : ℝ, ‖u‖ = 1 ∧ 0 < φ ∧ φ < Real.pi / 2 ∧
          2 * r * φ ≤ 4 * b ∧
          InjOn (circleMap (0 : Space 2) r u) (Icc (-φ) φ) ∧
          circleMap (0 : Space 2) r u '' Icc (-φ) φ = sphere (0 : Space 2) r ∩ closedBall y b ∧
          circleMap (0 : Space 2) r u '' Ioo (-φ) φ = sphere (0 : Space 2) r ∩ ball y b ∧
          circleMap (0 : Space 2) r u (-φ) = p ∧
          circleMap (0 : Space 2) r u φ = q := by
  have hne_cb : (sphere (0 : Space 2) r ∩ closedBall y b).Nonempty :=
    hne.mono (inter_subset_inter_right _ ball_subset_closedBall)
  rcases boundary_inter_closedBall_point_or_arc hb hbr hne_cb with
    ⟨_, _, _, _, hempty⟩ | harc
  · exfalso
    rcases hne with ⟨z, hz⟩
    rw [hempty] at hz
    exact hz
  · exact harc

end OneDiscInReferenceDisc

section TwoDiscsRadicalAxis

/-!
### Lemma 6.2(ii): Two-disc boundary intersection via the radical axis
-/

/-- Difference of powers with respect to `sphere x a` and `sphere y b`; its zero set is
the radical axis of the two circles. -/
def radAxis (x : Space 2) (a : ℝ) (y : Space 2) (b : ℝ) (z : Space 2) : ℝ :=
  (‖z - x‖ ^ 2 - a ^ 2) - (‖z - y‖ ^ 2 - b ^ 2)

lemma radAxis_combo (x y p q : Space 2) (a b t : ℝ) :
    radAxis x a y b ((1 - t) • p + t • q) =
      (1 - t) * radAxis x a y b p + t * radAxis x a y b q := by
  simp only [radAxis, space2_norm_sq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma radAxis_sub (x y z₁ z₂ : Space 2) (a b : ℝ) :
    radAxis x a y b z₁ - radAxis x a y b z₂ = 2 * inner ℝ (y - x) (z₁ - z₂) := by
  simp only [radAxis, space2_norm_sq, space2_inner, PiLp.sub_apply]
  ring

private lemma abs_lt_of_sq_lt_sq {u v : ℝ} (hv : 0 < v) (h : u ^ 2 < v ^ 2) : |u| < v :=
  abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma eq_of_sq_eq_sq_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u ^ 2 = v ^ 2) :
    u = v := by
  nlinarith

private lemma le_of_sq_le_sq_of_nonneg {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  nlinarith

private lemma lt_of_sq_lt_sq_of_nonneg {u v : ℝ} (hv : 0 ≤ v) (h : u ^ 2 < v ^ 2) : u < v := by
  nlinarith

private lemma sq_lt_sq_of_nonneg_lt {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : u ^ 2 < v ^ 2 := by
  nlinarith

private lemma sq_le_sq_of_nonneg_le {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : u ^ 2 ≤ v ^ 2 := by
  nlinarith

private lemma rho_lt_h_sub_abs {ρ₀ s₀ α_x h : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hα : |α_x| < h)
    (hm : (s₀ + α_x) ^ 2 ≤ ρ₀ ^ 2)
    (hp : ρ₀ ^ 2 < (s₀ + h) ^ 2)
    (hn : ρ₀ ^ 2 < (s₀ - h) ^ 2) :
    ρ₀ < h - |s₀| := by
  rcases abs_lt.mp hα with ⟨hα1, hα2⟩
  by_cases hs₀ : 0 ≤ s₀
  · rw [abs_of_nonneg hs₀]
    have hs_lt : s₀ < h := by
      by_contra hge
      nlinarith
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hs₀)]
    have hs_gt : -h < s₀ := by
      by_contra hle
      nlinarith
    nlinarith

private lemma exists_radical_axis_point {r a b : ℝ} {x y p₀ u₁ : Space 2}
    (hp₀D : ‖p₀‖ ≤ r) (hp₀x : ‖p₀ - x‖ = a)
    (hu₁D : ‖u₁‖ ≤ r) (hu₁x : ‖u₁ - x‖ < a)
    (hfp₀ : 0 < radAxis x a y b p₀) (hfu₁ : radAxis x a y b u₁ < 0) :
    ∃ m : Space 2, ‖m‖ ≤ r ∧ ‖m - x‖ < a ∧ radAxis x a y b m = 0 := by
  let denom := radAxis x a y b p₀ - radAxis x a y b u₁
  have hdenom : 0 < denom := by dsimp [denom]; linarith
  let t₀ := radAxis x a y b p₀ / denom
  have ht₀_pos : 0 < t₀ := div_pos hfp₀ hdenom
  have ht₀_lt : t₀ < 1 := (div_lt_one hdenom).mpr (by dsimp [denom]; linarith)
  let m : Space 2 := (1 - t₀) • p₀ + t₀ • u₁
  refine ⟨m, ?_, ?_, ?_⟩
  · calc ‖(1 - t₀) • p₀ + t₀ • u₁‖
        ≤ ‖(1 - t₀) • p₀‖ + ‖t₀ • u₁‖ := norm_add_le _ _
      _ = (1 - t₀) * ‖p₀‖ + t₀ * ‖u₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht₀_pos.le]
      _ ≤ (1 - t₀) * r + t₀ * r := by nlinarith
      _ = r := by ring
  · have hsub_m : m - x = (1 - t₀) • (p₀ - x) + t₀ • (u₁ - x) := by
      dsimp [m]; module
    rw [hsub_m]
    calc ‖(1 - t₀) • (p₀ - x) + t₀ • (u₁ - x)‖
        ≤ ‖(1 - t₀) • (p₀ - x)‖ + ‖t₀ • (u₁ - x)‖ := norm_add_le _ _
      _ = (1 - t₀) * ‖p₀ - x‖ + t₀ * ‖u₁ - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg ht₀_pos.le]
      _ < (1 - t₀) * a + t₀ * a := by nlinarith
      _ = a := by ring
  · dsimp [m]
    rw [radAxis_combo]
    dsimp [t₀, denom]
    have hne0 : radAxis x a y b p₀ - radAxis x a y b u₁ ≠ 0 := hdenom.ne'
    field_simp [hne0]
    ring

private lemma cap_sliver_ineq {r ρ₀ h s₀ ξ₀ ξ c s : ℝ}
    (hr : 0 < r) (hρ₀ : 0 ≤ ρ₀) (hρ_lt : ρ₀ < h - |s₀|)
    (hξ₀ : 9 * r / 10 < ξ₀) (hc : |c| < r / 10) (hξ_pos : 0 < ξ)
    (hnorm : (ξ₀ + ξ) ^ 2 + (s₀ + s) ^ 2 ≤ r ^ 2)
    (hρ_eq : ρ₀ ^ 2 = r ^ 2 - ξ₀ ^ 2) :
    ξ ^ 2 - 2 * c * ξ + s ^ 2 - h ^ 2 < 0 := by
  let u := |s₀ + s|
  have hu0 : 0 ≤ u := abs_nonneg _
  have hu_sq : u ^ 2 = (s₀ + s) ^ 2 := sq_abs _
  have hu_le : u ≤ ρ₀ := by
    have : u ^ 2 ≤ ρ₀ ^ 2 := by nlinarith
    nlinarith
  have hξ_sum_le : ξ₀ + ξ ≤ r := by nlinarith
  have hξ_lt : ξ < r / 10 := by linarith
  have hc_bounds := abs_lt.mp hc
  have hlin_ξ : ξ - 2 * c < ξ₀ := by linarith
  have hquad_ξ : ξ ^ 2 - 2 * c * ξ < ξ * ξ₀ := by
    have : ξ * (ξ - 2 * c) < ξ * ξ₀ := mul_lt_mul_of_pos_left hlin_ξ hξ_pos
    linarith
  have hprod_ξ : 2 * (ξ * ξ₀) ≤ ρ₀ ^ 2 - u ^ 2 := by nlinarith
  have hs_abs : |s| ≤ u + |s₀| := by
    have := abs_sub (s₀ + s) s₀
    simpa [u] using this
  have hh_sub : ρ₀ - u ≤ h - |s| := by linarith
  have hh_add : (ρ₀ + u) / 2 ≤ h + |s| := by
    linarith [abs_nonneg s, abs_nonneg s₀]
  have hhs_sq : (ρ₀ ^ 2 - u ^ 2) / 2 ≤ h ^ 2 - s ^ 2 := by
    have hmul : (ρ₀ - u) * ((ρ₀ + u) / 2) ≤ (h - |s|) * (h + |s|) :=
      mul_le_mul hh_sub hh_add (by positivity) (by linarith)
    have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
    linarith
  linarith

/-- Key radical-axis theorem for Lemma 6.2(ii):
Let `D = closedBall 0 r` with `r > 0`, and let `ball x a`, `ball y b` have radii `0 < a < r / 10`
and `0 < b < r / 10` such that `D ∩ ball x a` is not contained in `D ∩ ball y b`.
If `C_j = D ∩ sphere x a` meets `closedBall y b`, then `C_j` meets `C_k = D ∩ sphere y b`. -/
theorem disc_inter_sphere_meets_sphere_of_not_subset {r a b : ℝ} {x y : Space 2}
    (hr : 0 < r) (ha : 0 < a) (har : a < r / 10) (hb : 0 < b) (hbr : b < r / 10)
    (hnot_sub : ¬ (closedBall (0 : Space 2) r ∩ ball x a ⊆ closedBall (0 : Space 2) r ∩ ball y b))
    (hmeet : ((closedBall (0 : Space 2) r ∩ sphere x a) ∩ closedBall y b).Nonempty) :
    ((closedBall (0 : Space 2) r ∩ sphere x a) ∩
      (closedBall (0 : Space 2) r ∩ sphere y b)).Nonempty := by
  rcases hmeet with ⟨p₀, ⟨hp₀D, hp₀x⟩, hp₀y⟩
  have hp₀D' : ‖p₀‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hp₀D
  have hp₀x' : ‖p₀ - x‖ = a := by simpa [mem_sphere, dist_eq_norm] using hp₀x
  have hp₀y' : ‖p₀ - y‖ ≤ b := by simpa [mem_closedBall, dist_eq_norm] using hp₀y
  rcases eq_or_lt_of_le hp₀y' with hp₀y_eq | hp₀y_lt
  · refine ⟨p₀, ⟨hp₀D, hp₀x⟩, hp₀D, ?_⟩
    simpa [mem_sphere, dist_eq_norm] using hp₀y_eq
  · rcases Set.not_subset.mp hnot_sub with ⟨u₁, ⟨hu₁D, hu₁x⟩, hu₁_not⟩
    have hu₁D' : ‖u₁‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hu₁D
    have hu₁x' : ‖u₁ - x‖ < a := by simpa [mem_ball, dist_eq_norm] using hu₁x
    have hu₁y' : b ≤ ‖u₁ - y‖ := by
      have : u₁ ∉ ball y b := fun h => hu₁_not ⟨hu₁D, h⟩
      simpa [mem_ball, dist_eq_norm] using this
    have hfp₀ : 0 < radAxis x a y b p₀ := by
      have hy2 : ‖p₀ - y‖ ^ 2 < b ^ 2 := sq_lt_sq_of_nonneg_lt (norm_nonneg _) hp₀y_lt
      dsimp [radAxis]
      rw [hp₀x']
      linarith
    have hfu₁ : radAxis x a y b u₁ < 0 := by
      have hx2 : ‖u₁ - x‖ ^ 2 < a ^ 2 := sq_lt_sq_of_nonneg_lt (norm_nonneg _) hu₁x'
      have hy2 : b ^ 2 ≤ ‖u₁ - y‖ ^ 2 := sq_le_sq_of_nonneg_le hb.le hu₁y'
      dsimp [radAxis]
      linarith
    have hxy_ne : x ≠ y := by
      intro hEq
      subst hEq
      have hsame : radAxis x a x b p₀ = radAxis x a x b u₁ := by
        dsimp [radAxis]; ring
      linarith
    -- Join `p₀` to `u₁` inside `closedBall 0 r` to hit the radical axis at `m`
    rcases exists_radical_axis_point hp₀D' hp₀x' hu₁D' hu₁x' hfp₀ hfu₁ with
      ⟨m, hmD, hmx, hfm⟩
    -- Set up the orthonormal frame `(n, w = perp n)` along `y - x` and the radical axis
    obtain ⟨L, n, hL, hn, hyx_n⟩ : ∃ L : ℝ, ∃ n : Space 2,
        0 < L ∧ ‖n‖ = 1 ∧ y - x = L • n := by
      refine ⟨‖y - x‖, ‖y - x‖⁻¹ • (y - x),
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy_ne)), ?_, ?_⟩
      · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy_ne))
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      · have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy_ne))
        simp [smul_smul, mul_inv_cancel₀ hpos.ne']
    let w : Space 2 := perp n
    obtain ⟨p_mid, α_x, ξ_x, hmp_eq, hx_eq⟩ :
        ∃ p_mid : Space 2, ∃ α_x ξ_x : ℝ,
          m - p_mid = α_x • w ∧ x - p_mid = ξ_x • n := by
      let α₀ := inner ℝ (m - x) w
      let pm := m - α₀ • w
      refine ⟨pm, α₀, inner ℝ (x - pm) n, by dsimp [pm]; abel, ?_⟩
      have hxp_w : inner ℝ (x - pm) w = 0 := by
        have hrew : x - pm = -(m - x) + α₀ • w := by dsimp [pm]; abel
        have hw_sq : inner ℝ w w = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_perp, hn, one_pow]
        rw [hrew, inner_add_left, inner_neg_left, real_inner_smul_left, hw_sq, mul_one]
        dsimp [α₀]
        ring
      have hdec := ortho_decomp hn (x - pm)
      change x - pm = inner ℝ (x - pm) n • n + inner ℝ (x - pm) w • w at hdec
      rw [hxp_w, zero_smul, add_zero] at hdec
      exact hdec
    let ξ_y := ξ_x + L
    have hy_eq : y - p_mid = ξ_y • n := by
      calc y - p_mid = (y - x) + (x - p_mid) := by abel
        _ = L • n + ξ_x • n := by rw [hyx_n, hx_eq]
        _ = ξ_y • n := by dsimp [ξ_y]; module
    have hmx_sq : ‖m - x‖ ^ 2 = ξ_x ^ 2 + α_x ^ 2 := by
      have hrew : m - x = (-ξ_x) • n + α_x • perp n := by
        calc m - x = (m - p_mid) - (x - p_mid) := by abel
          _ = α_x • w - ξ_x • n := by rw [hmp_eq, hx_eq]
          _ = (-ξ_x) • n + α_x • perp n := by dsimp [w]; module
      rw [hrew, norm_sq_ortho hn]
      ring
    have hmy_sq : ‖m - y‖ ^ 2 = ξ_y ^ 2 + α_x ^ 2 := by
      have hrew : m - y = (-ξ_y) • n + α_x • perp n := by
        calc m - y = (m - p_mid) - (y - p_mid) := by abel
          _ = α_x • w - ξ_y • n := by rw [hmp_eq, hy_eq]
          _ = (-ξ_y) • n + α_x • perp n := by dsimp [w]; module
      rw [hrew, norm_sq_ortho hn]
      ring
    have hmx_lt_sq : ξ_x ^ 2 + α_x ^ 2 < a ^ 2 := by
      rw [← hmx_sq]
      exact sq_lt_sq_of_nonneg_lt (norm_nonneg _) hmx
    have hrad_m : a ^ 2 - ξ_x ^ 2 = b ^ 2 - ξ_y ^ 2 := by
      dsimp [radAxis] at hfm
      rw [hmx_sq, hmy_sq] at hfm
      linarith
    -- Construct the two radical-axis circle intersections `p_plus` and `p_minus`
    obtain ⟨h, hh_pos, hh_sq_x⟩ : ∃ h : ℝ, 0 < h ∧ h ^ 2 = a ^ 2 - ξ_x ^ 2 :=
      ⟨Real.sqrt (a ^ 2 - ξ_x ^ 2),
        Real.sqrt_pos.mpr (by linarith [sq_nonneg α_x]),
        Real.sq_sqrt (by linarith [sq_nonneg α_x])⟩
    have hh_sq_y : h ^ 2 = b ^ 2 - ξ_y ^ 2 := by linarith
    have hh_le_a : h ≤ a := le_of_sq_le_sq_of_nonneg ha.le (by linarith [sq_nonneg ξ_x])
    have hα_abs : |α_x| < h := abs_lt_of_sq_lt_sq hh_pos (by linarith)
    have hξx_abs : |ξ_x| < a := abs_lt_of_sq_lt_sq ha (by linarith [sq_pos_of_pos hh_pos])
    have hξy_abs : |ξ_y| < b := abs_lt_of_sq_lt_sq hb (by linarith [sq_pos_of_pos hh_pos])
    let p_plus : Space 2 := p_mid + h • w
    let p_minus : Space 2 := p_mid - h • w
    have hp_spheres : ∀ s : ℝ, s ^ 2 = h ^ 2 →
        p_mid + s • w ∈ sphere x a ∧ p_mid + s • w ∈ sphere y b := by
      intro s hs
      have h1 : (p_mid + s • w) - x = (-ξ_x) • n + s • perp n := by
        calc (p_mid + s • w) - x = -(x - p_mid) + s • w := by abel
          _ = (-ξ_x) • n + s • perp n := by rw [hx_eq]; dsimp [w]; module
      have h2 : (p_mid + s • w) - y = (-ξ_y) • n + s • perp n := by
        calc (p_mid + s • w) - y = -(y - p_mid) + s • w := by abel
          _ = (-ξ_y) • n + s • perp n := by rw [hy_eq]; dsimp [w]; module
      have hnx : ‖(p_mid + s • w) - x‖ ^ 2 = a ^ 2 := by
        rw [h1, norm_sq_ortho hn, hs]; linarith
      have hny : ‖(p_mid + s • w) - y‖ ^ 2 = b ^ 2 := by
        rw [h2, norm_sq_ortho hn, hs]; linarith
      refine ⟨?_, ?_⟩
      · rw [mem_sphere, dist_eq_norm]
        exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) ha.le hnx
      · rw [mem_sphere, dist_eq_norm]
        exact eq_of_sq_eq_sq_of_nonneg (norm_nonneg _) hb.le hny
    -- Distinguish whether either crossing lies in `D = closedBall 0 r` or both lie outside `D`
    by_cases hp_plus_in : ‖p_plus‖ ≤ r
    · rcases hp_spheres h rfl with ⟨h1, h2⟩
      have hD : p_plus ∈ closedBall (0 : Space 2) r := by
        simpa [mem_closedBall, dist_zero_right] using hp_plus_in
      exact ⟨p_plus, ⟨hD, h1⟩, ⟨hD, h2⟩⟩
    · by_cases hp_minus_in : ‖p_minus‖ ≤ r
      · rcases hp_spheres (-h) (by ring) with ⟨h1, h2⟩
        have hEq_pm : p_mid + (-h) • w = p_minus := by dsimp [p_minus]; module
        rw [hEq_pm] at h1 h2
        have hD : p_minus ∈ closedBall (0 : Space 2) r := by
          simpa [mem_closedBall, dist_zero_right] using hp_minus_in
        exact ⟨p_minus, ⟨hD, h1⟩, ⟨hD, h2⟩⟩
      · exfalso
        have hp_plus_out : r < ‖p_plus‖ := lt_of_not_ge hp_plus_in
        have hp_minus_out : r < ‖p_minus‖ := lt_of_not_ge hp_minus_in
        let ξ₀ := inner ℝ p_mid n
        let s₀ := inner ℝ p_mid w
        have hp_mid_dec : p_mid = ξ₀ • n + s₀ • perp n := ortho_decomp hn p_mid
        have hp_plus_sq : r ^ 2 < ξ₀ ^ 2 + (s₀ + h) ^ 2 := by
          have hrew : p_plus = ξ₀ • n + (s₀ + h) • perp n := by
            dsimp [p_plus, w]; rw [hp_mid_dec]; module
          have hEq : ‖p_plus‖ ^ 2 = ξ₀ ^ 2 + (s₀ + h) ^ 2 := by rw [hrew, norm_sq_ortho hn]
          rw [← hEq]
          exact sq_lt_sq_of_nonneg_lt hr.le hp_plus_out
        have hp_minus_sq : r ^ 2 < ξ₀ ^ 2 + (s₀ - h) ^ 2 := by
          have hrew : p_minus = ξ₀ • n + (s₀ - h) • perp n := by
            dsimp [p_minus, w]; rw [hp_mid_dec]; module
          have hEq : ‖p_minus‖ ^ 2 = ξ₀ ^ 2 + (s₀ - h) ^ 2 := by rw [hrew, norm_sq_ortho hn]
          rw [← hEq]
          exact sq_lt_sq_of_nonneg_lt hr.le hp_minus_out
        have hm_sq : ξ₀ ^ 2 + (s₀ + α_x) ^ 2 ≤ r ^ 2 := by
          have hrew : m = ξ₀ • n + (s₀ + α_x) • perp n := by
            have : m = p_mid + α_x • w := by rw [← hmp_eq]; abel
            rw [this, hp_mid_dec]; dsimp [w]; module
          have hEq : ‖m‖ ^ 2 = ξ₀ ^ 2 + (s₀ + α_x) ^ 2 := by rw [hrew, norm_sq_ortho hn]
          rw [← hEq]
          exact sq_le_sq_of_nonneg_le (norm_nonneg _) hmD
        obtain ⟨ρ₀, hρ₀_nonneg, hρ₀_sq⟩ : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ ^ 2 = r ^ 2 - ξ₀ ^ 2 :=
          ⟨Real.sqrt (r ^ 2 - ξ₀ ^ 2), Real.sqrt_nonneg _,
            Real.sq_sqrt (by linarith [sq_nonneg (s₀ + α_x)])⟩
        have hρ_lt : ρ₀ < h - |s₀| :=
          rho_lt_h_sub_abs hρ₀_nonneg hα_abs (by linarith) (by linarith) (by linarith)
        have hξ₀_big : (9 * r / 10) ^ 2 < ξ₀ ^ 2 := by
          have hρ_lt_r10 : ρ₀ < r / 10 := by linarith [abs_nonneg s₀]
          have hρ_sq_lt : ρ₀ ^ 2 < (r / 10) ^ 2 := sq_lt_sq_of_nonneg_lt hρ₀_nonneg hρ_lt_r10
          have h99 : (9 * r / 10) ^ 2 ≤ r ^ 2 - (r / 10) ^ 2 := by
            have : r ^ 2 - (r / 10) ^ 2 - (9 * r / 10) ^ 2 = 18 / 100 * r ^ 2 := by ring
            linarith [sq_nonneg r]
          linarith
        -- Coordinate identities for an arbitrary point `z` relative to `p_mid`
        have hcoord : ∀ z : Space 2,
            let ξ := inner ℝ (z - p_mid) n
            let s := inner ℝ (z - p_mid) w
            ‖z‖ ^ 2 = (ξ₀ + ξ) ^ 2 + (s₀ + s) ^ 2 ∧
            ‖z - x‖ ^ 2 - a ^ 2 = ξ ^ 2 - 2 * ξ_x * ξ + s ^ 2 - h ^ 2 ∧
            ‖z - y‖ ^ 2 - b ^ 2 = ξ ^ 2 - 2 * ξ_y * ξ + s ^ 2 - h ^ 2 ∧
            radAxis x a y b z = 2 * L * ξ := by
          intro z ξ s
          have hz_dec : z - p_mid = ξ • n + s • perp n := ortho_decomp hn (z - p_mid)
          have hz0 : z = (ξ₀ + ξ) • n + (s₀ + s) • perp n := by
            calc z = p_mid + (z - p_mid) := by abel
              _ = (ξ₀ • n + s₀ • perp n) + (ξ • n + s • perp n) := by rw [hz_dec, hp_mid_dec]
              _ = (ξ₀ + ξ) • n + (s₀ + s) • perp n := by module
          have hzx : z - x = (ξ - ξ_x) • n + s • perp n := by
            calc z - x = (z - p_mid) - (x - p_mid) := by abel
              _ = (ξ • n + s • perp n) - ξ_x • n := by rw [hz_dec, hx_eq]
              _ = (ξ - ξ_x) • n + s • perp n := by module
          have hzy : z - y = (ξ - ξ_y) • n + s • perp n := by
            calc z - y = (z - p_mid) - (y - p_mid) := by abel
              _ = (ξ • n + s • perp n) - ξ_y • n := by rw [hz_dec, hy_eq]
              _ = (ξ - ξ_y) • n + s • perp n := by module
          have eq0 : ‖z‖ ^ 2 = (ξ₀ + ξ) ^ 2 + (s₀ + s) ^ 2 := by rw [hz0, norm_sq_ortho hn]
          have eqx : ‖z - x‖ ^ 2 - a ^ 2 = ξ ^ 2 - 2 * ξ_x * ξ + s ^ 2 - h ^ 2 := by
            rw [hzx, norm_sq_ortho hn]
            linarith
          have eqy : ‖z - y‖ ^ 2 - b ^ 2 = ξ ^ 2 - 2 * ξ_y * ξ + s ^ 2 - h ^ 2 := by
            rw [hzy, norm_sq_ortho hn]
            linarith
          refine ⟨eq0, eqx, eqy, ?_⟩
          dsimp [radAxis, ξ_y] at eqy ⊢
          linarith
        have h9r_nonneg : 0 ≤ 9 * r / 10 := by positivity
        by_cases hξ₀_sign : 0 ≤ ξ₀
        · have hξ₀_gt : 9 * r / 10 < ξ₀ := lt_of_sq_lt_sq_of_nonneg hξ₀_sign hξ₀_big
          rcases hcoord p₀ with ⟨hp₀_0, hp₀_x, -, hp₀_rad⟩
          let ξ_p := inner ℝ (p₀ - p_mid) n
          let s_p := inner ℝ (p₀ - p_mid) w
          have hξp_pos : 0 < ξ_p := by
            have h2L : 0 < 2 * L := by positivity
            have hmul : 0 < (2 * L) * ξ_p := by
              have : 2 * L * ξ_p = radAxis x a y b p₀ := hp₀_rad.symm
              linarith
            exact pos_of_mul_pos_right hmul h2L.le
          have hp₀_norm : (ξ₀ + ξ_p) ^ 2 + (s₀ + s_p) ^ 2 ≤ r ^ 2 := by
            rw [← hp₀_0]
            exact sq_le_sq_of_nonneg_le (norm_nonneg _) hp₀D'
          have hcx : |ξ_x| < r / 10 := lt_trans hξx_abs har
          have hlt := cap_sliver_ineq hr hρ₀_nonneg hρ_lt hξ₀_gt hcx hξp_pos hp₀_norm hρ₀_sq
          rw [← hp₀_x, hp₀x'] at hlt
          linarith
        · have hξ₀_gt : 9 * r / 10 < -ξ₀ := by
            have hneg_pos : 0 ≤ -ξ₀ := by linarith [lt_of_not_ge hξ₀_sign]
            have hbig' : (9 * r / 10) ^ 2 < (-ξ₀) ^ 2 := by rw [neg_sq]; exact hξ₀_big
            exact lt_of_sq_lt_sq_of_nonneg hneg_pos hbig'
          rcases hcoord u₁ with ⟨hu₁_0, -, hu₁_y, hu₁_rad⟩
          let ξ_u := inner ℝ (u₁ - p_mid) n
          let s_u := inner ℝ (u₁ - p_mid) w
          have hξu_pos : 0 < -ξ_u := by
            have h2L : 0 < 2 * L := by positivity
            have hmul : 0 < (2 * L) * (-ξ_u) := by
              have : 2 * L * ξ_u = radAxis x a y b u₁ := hu₁_rad.symm
              linarith
            exact pos_of_mul_pos_right hmul h2L.le
          have hu₁_norm : ((-ξ₀) + (-ξ_u)) ^ 2 + (s₀ + s_u) ^ 2 ≤ r ^ 2 := by
            have : ((-ξ₀) + (-ξ_u)) ^ 2 = (ξ₀ + ξ_u) ^ 2 := by ring
            rw [this, ← hu₁_0]
            exact sq_le_sq_of_nonneg_le (norm_nonneg _) hu₁D'
          have hρ_neg : ρ₀ ^ 2 = r ^ 2 - (-ξ₀) ^ 2 := by rw [neg_sq]; exact hρ₀_sq
          have hcy : |-ξ_y| < r / 10 := by rw [abs_neg]; exact lt_trans hξy_abs hbr
          have hlt := cap_sliver_ineq hr hρ₀_nonneg hρ_lt hξ₀_gt hcy hξu_pos hu₁_norm hρ_neg
          have hrew : (-ξ_u) ^ 2 - 2 * (-ξ_y) * (-ξ_u) + s_u ^ 2 - h ^ 2 =
              ξ_u ^ 2 - 2 * ξ_y * ξ_u + s_u ^ 2 - h ^ 2 := by ring
          rw [hrew, ← hu₁_y] at hlt
          have hy2 : b ^ 2 ≤ ‖u₁ - y‖ ^ 2 := sq_le_sq_of_nonneg_le hb.le hu₁y'
          linarith

/-- Symmetric two-disc formulation of Lemma 6.2(ii) with both smallness and both non-containment
hypotheses from the paper. -/
theorem disc_inter_sphere_meets_sphere {r a b : ℝ} {x y : Space 2}
    (hr : 0 < r) (ha : 0 < a) (har : a < r / 10) (hb : 0 < b) (hbr : b < r / 10)
    (hnot_xy : ¬ (closedBall (0 : Space 2) r ∩ ball x a ⊆ closedBall (0 : Space 2) r ∩ ball y b))
    (_hnot_yx : ¬ (closedBall (0 : Space 2) r ∩ ball y b ⊆ closedBall (0 : Space 2) r ∩ ball x a))
    (hmeet : ((closedBall (0 : Space 2) r ∩ sphere x a) ∩ closedBall y b).Nonempty) :
    ((closedBall (0 : Space 2) r ∩ sphere x a) ∩ sphere y b).Nonempty := by
  rcases disc_inter_sphere_meets_sphere_of_not_subset hr ha har hb hbr hnot_xy hmeet with
    ⟨p, hp1, hp2⟩
  exact ⟨p, hp1, hp2.2⟩

/-- Symmetric two-disc formulation of Lemma 6.2(ii) returning an element of `C_j ∩ C_k`. -/
theorem disc_inter_sphere_meets_disc_inter_sphere {r a b : ℝ} {x y : Space 2}
    (hr : 0 < r) (ha : 0 < a) (har : a < r / 10) (hb : 0 < b) (hbr : b < r / 10)
    (hnot_xy : ¬ (closedBall (0 : Space 2) r ∩ ball x a ⊆ closedBall (0 : Space 2) r ∩ ball y b))
    (_hnot_yx : ¬ (closedBall (0 : Space 2) r ∩ ball y b ⊆ closedBall (0 : Space 2) r ∩ ball x a))
    (hmeet : ((closedBall (0 : Space 2) r ∩ sphere x a) ∩ closedBall y b).Nonempty) :
    ((closedBall (0 : Space 2) r ∩ sphere x a) ∩
      (closedBall (0 : Space 2) r ∩ sphere y b)).Nonempty :=
  disc_inter_sphere_meets_sphere_of_not_subset hr ha har hb hbr hnot_xy hmeet

/-- Any preconnected subset of `D = closedBall 0 r` that meets `closedBall y b` and avoids
`C_k = D ∩ sphere y b` lies inside the open disc `ball y b`. -/
theorem subset_ball_of_isPreconnected_disjoint_disc_inter_sphere {r b : ℝ} {y : Space 2}
    {S : Set (Space 2)} (hSD : S ⊆ closedBall (0 : Space 2) r)
    (hS : IsPreconnected S) (hmeet : (S ∩ closedBall y b).Nonempty)
    (hdisj : Disjoint S (closedBall (0 : Space 2) r ∩ sphere y b)) :
    S ⊆ ball y b := by
  have hno_sp : ∀ z ∈ S, z ∉ sphere y b := by
    intro z hz hsp
    exact hdisj.le_bot ⟨hz, ⟨hSD hz, hsp⟩⟩
  have hsub_union : S ⊆ ball y b ∪ (closedBall y b)ᶜ := by
    intro z hz
    by_cases hcb : z ∈ closedBall y b
    · left
      rcases lt_or_eq_of_le (mem_closedBall.mp hcb) with hlt | heq
      · exact mem_ball.mpr hlt
      · exact (hno_sp z hz (mem_sphere.mpr heq)).elim
    · exact Or.inr hcb
  have hmeet_ball : (S ∩ ball y b).Nonempty := by
    rcases hmeet with ⟨z, hzS, hzcb⟩
    refine ⟨z, hzS, ?_⟩
    rcases lt_or_eq_of_le (mem_closedBall.mp hzcb) with hlt | heq
    · exact mem_ball.mpr hlt
    · exact (hno_sp z hzS (mem_sphere.mpr heq)).elim
  by_contra hnot
  rcases Set.not_subset.mp hnot with ⟨w, hwS, hwnot⟩
  have hw_compl : w ∈ (closedBall y b)ᶜ := by
    rcases hsub_union hwS with hwb | hwc
    · exact (hwnot hwb).elim
    · exact hwc
  have hinter := hS (ball y b) (closedBall y b)ᶜ isOpen_ball isClosed_closedBall.isOpen_compl
    hsub_union hmeet_ball ⟨w, hwS, hw_compl⟩
  rcases hinter with ⟨z, -, hzb, hzc⟩
  exact hzc (ball_subset_closedBall hzb)

theorem subset_ball_and_closure_subset_closedBall {r b : ℝ} {y : Space 2}
    {S : Set (Space 2)} (hSD : S ⊆ closedBall (0 : Space 2) r)
    (hS : IsPreconnected S) (hmeet : (S ∩ closedBall y b).Nonempty)
    (hdisj : Disjoint S (closedBall (0 : Space 2) r ∩ sphere y b)) :
    S ⊆ ball y b ∧ closure S ⊆ closedBall y b := by
  have hsub := subset_ball_of_isPreconnected_disjoint_disc_inter_sphere hSD hS hmeet hdisj
  exact ⟨hsub, isClosed_closedBall.closure_subset_iff.mpr (hsub.trans ball_subset_closedBall)⟩

end TwoDiscsRadicalAxis

section FullLemma62

/-!
### Full Finite-Family Statement of Lemma 6.2 and Irredundant Subcover Extraction
-/

/-- Given a finite family of sets covering `D`, one can drop sets not meeting `D` and iteratively
remove any set whose trace on `D` is contained in that of another remaining set.
The resulting subcover has nonempty, pairwise non-nested traces. -/
theorem exists_irredundant_subcover {α ι : Type*} [DecidableEq ι]
    (D : Set α) (B : ι → Set α) (I : Finset ι)
    (hcov : D ⊆ ⋃ i ∈ I, B i) :
    ∃ J ⊆ I,
      (D ⊆ ⋃ i ∈ J, B i) ∧
      (∀ i ∈ J, (D ∩ B i).Nonempty) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ (D ∩ B i ⊆ D ∩ B j)) := by
  induction hn : I.card generalizing I with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hn
    refine ⟨∅, Finset.Subset.refl _, hcov, ?_, ?_⟩ <;> simp
  | succ k ih =>
    by_cases hempty : ∃ i ∈ I, D ∩ B i = ∅
    · rcases hempty with ⟨i₀, hi₀, hDB₀⟩
      let I' := I.erase i₀
      have hcard' : I'.card = k := by
        rw [Finset.card_erase_of_mem hi₀, hn, Nat.add_sub_cancel]
      have hcov' : D ⊆ ⋃ i ∈ I', B i := by
        intro z hz
        have hzU := hcov hz
        simp only [mem_iUnion, exists_prop] at hzU ⊢
        rcases hzU with ⟨i, hi, hzi⟩
        have hne : i ≠ i₀ := by
          intro rfl
          have : z ∈ (∅ : Set α) := hDB₀ ▸ ⟨hz, hzi⟩
          exact this.elim
        exact ⟨i, Finset.mem_erase.mpr ⟨hne, hi⟩, hzi⟩
      rcases ih I' hcov' hcard' with ⟨J, hJI', hJcov, hJne, hJirr⟩
      exact ⟨J, hJI'.trans (Finset.erase_subset i₀ I), hJcov, hJne, hJirr⟩
    · by_cases hred : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ D ∩ B i ⊆ D ∩ B j
      · rcases hred with ⟨i₀, hi₀, j₀, hj₀, hij, hsub₀⟩
        let I' := I.erase i₀
        have hcard' : I'.card = k := by
          rw [Finset.card_erase_of_mem hi₀, hn, Nat.add_sub_cancel]
        have hcov' : D ⊆ ⋃ i ∈ I', B i := by
          intro z hz
          have hzU := hcov hz
          simp only [mem_iUnion, exists_prop] at hzU ⊢
          rcases hzU with ⟨i, hi, hzi⟩
          by_cases hEq : i = i₀
          · subst hEq
            have hz_j₀ : z ∈ D ∩ B j₀ := hsub₀ ⟨hz, hzi⟩
            exact ⟨j₀, Finset.mem_erase.mpr ⟨hij.symm, hj₀⟩, hz_j₀.2⟩
          · exact ⟨i, Finset.mem_erase.mpr ⟨hEq, hi⟩, hzi⟩
        rcases ih I' hcov' hcard' with ⟨J, hJI', hJcov, hJne, hJirr⟩
        exact ⟨J, hJI'.trans (Finset.erase_subset i₀ I), hJcov, hJne, hJirr⟩
      · refine ⟨I, Finset.Subset.refl _, hcov, ?_, ?_⟩
        · intro i hi
          rw [← Set.ne_empty_iff_nonempty]
          intro hE
          exact hempty ⟨i, hi, hE⟩
        · intro i hi j hj hij hsub
          exact hred ⟨i, hi, j, hj, hij, hsub⟩

/-- Full statement of Lemma 6.2 in `Space 2` for `D = closedBall 0 r` and a family of open discs
`B i = ball (x i) (a i)` of radii `0 < a i < r / 10` with nonempty, pairwise non-nested traces
on `D`, where `C i = D ∩ sphere (x i) (a i)`:
* (i) Each `C i` is nonempty, compact, and path-connected (hence connected), and is either the full
  circle `sphere (x i) (a i)` (inside `D`) or a nondegenerate circular arc on `sphere (x i) (a i)`
  with its two distinct endpoints on `sphere 0 r = ∂D`.
* (ii) For `j ≠ k`, if `C j` meets `closedBall (x k) (a k)`, then `C j` meets `C k`.
* (iii) If `sphere 0 r = ∂D` meets `closedBall (x k) (a k)`, then
  `sphere 0 r ∩ closedBall (x k) (a k)` is nonempty, compact, and path-connected (hence connected),
  and is either a single point in `C k` or a nondegenerate circular arc on `sphere 0 r`
  whose two distinct endpoints lie in `C k`. The separate lemma
  `boundary_inter_closedBall_point_or_arc` gives the length bound `4 * a k`. -/
theorem lemma_6_2 {ι : Type*} {r : ℝ} (hr : 0 < r)
    (x : ι → Space 2) (a : ι → ℝ)
    (ha_pos : ∀ i, 0 < a i)
    (ha_small : ∀ i, a i < r / 10)
    (hne : ∀ i, (closedBall (0 : Space 2) r ∩ ball (x i) (a i)).Nonempty)
    (hirr : ∀ i j, i ≠ j →
      ¬ (closedBall (0 : Space 2) r ∩ ball (x i) (a i) ⊆
         closedBall (0 : Space 2) r ∩ ball (x j) (a j))) :
    let D := closedBall (0 : Space 2) r
    let C := fun i => D ∩ sphere (x i) (a i)
    (∀ i, IsPathConnected (C i) ∧ IsConnected (C i) ∧ IsCompact (C i) ∧
      ((closedBall (x i) (a i) ⊆ D ∧ C i = sphere (x i) (a i)) ∨
        ∃ p q : Space 2, ({p, q} : Set (Space 2)) = sphere (0 : Space 2) r ∩ sphere (x i) (a i) ∧
          IsCircularArc (C i) (x i) (a i) p q)) ∧
    (∀ j k, j ≠ k → (C j ∩ closedBall (x k) (a k)).Nonempty → (C j ∩ C k).Nonempty) ∧
    (∀ k, (sphere (0 : Space 2) r ∩ closedBall (x k) (a k)).Nonempty →
      IsPathConnected (sphere (0 : Space 2) r ∩ closedBall (x k) (a k)) ∧
      IsConnected (sphere (0 : Space 2) r ∩ closedBall (x k) (a k)) ∧
      ((∃ p ∈ C k, sphere (0 : Space 2) r ∩ closedBall (x k) (a k) = {p}) ∨
        ∃ p ∈ C k, ∃ q ∈ C k,
          ({p, q} : Set (Space 2)) = sphere (0 : Space 2) r ∩ sphere (x k) (a k) ∧
          IsCircularArc (sphere (0 : Space 2) r ∩ closedBall (x k) (a k)) (0 : Space 2) r p q)) := by
  intro D C
  have har : ∀ i, a i < r := fun i => lt_trans (ha_small i) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    refine ⟨isPathConnected_disc_inter_sphere (ha_pos i) (har i) (hne i),
      isConnected_disc_inter_sphere (ha_pos i) (har i) (hne i),
      isCompact_disc_inter_sphere r (a i) (x i), ?_⟩
    rcases disc_inter_sphere_circle_or_arc (ha_pos i) (har i) (hne i) with
      hcirc | ⟨p, q, hEnds, harc, -⟩
    · exact Or.inl hcirc
    · exact Or.inr ⟨p, q, hEnds, harc⟩
  · intro j k hjk hmeet
    exact disc_inter_sphere_meets_sphere_of_not_subset hr (ha_pos j) (ha_small j)
      (ha_pos k) (ha_small k) (hirr j k hjk) hmeet
  · intro k hmeet
    refine ⟨isPathConnected_boundary_inter_closedBall hmeet,
      isConnected_boundary_inter_closedBall hmeet, ?_⟩
    rcases boundary_inter_closedBall_point_or_arc (ha_pos k) (har k) hmeet with
      ⟨p, hpCk, hEq, -, -⟩ | ⟨p, hpCk, q, hqCk, hEnds, harc, -⟩
    · exact Or.inl ⟨p, hpCk, hEq⟩
    · exact Or.inr ⟨p, hpCk, q, hqCk, hEnds, harc⟩

end FullLemma62

end Elastic
