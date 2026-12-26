-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- InsideOut.lean - the inside-out map in Proposition 4.1, Step 2.
-- version 0.10 - Polar parametrization, the map on the planar annulus, descent to the fibre.
public import Elastic.SolidTorus
public import Elastic.RadialProfile

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff

namespace Elastic
namespace InsideOut

open Complex (I)

/-! ### Polar coordinates -/

theorem norm_real_mul_exp {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖(R : ℂ) * Complex.exp (θ * I)‖ = R := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]

theorem exp_eq_exp_iff {θ θ' : ℝ} :
    Complex.exp (θ * I) = Complex.exp (θ' * I) ↔ ∃ n : ℤ, θ = θ' + n * (2 * Real.pi) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ((θ : ℂ)) * I = ((θ' + n * (2 * Real.pi) : ℝ) : ℂ) * I := by
      rw [h]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h1
  · rw [h]; push_cast; ring

/-- Equality of two points in polar coordinates with positive radii. -/
theorem real_mul_exp_eq_iff {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') {θ θ' : ℝ} :
    (R : ℂ) * Complex.exp (θ * I) = R' * Complex.exp (θ' * I) ↔
      R = R' ∧ ∃ n : ℤ, θ = θ' + n * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 : R = R' := by
      rw [← norm_real_mul_exp hR.le θ, h, norm_real_mul_exp hR'.le]
    refine ⟨h1, exp_eq_exp_iff.mp ?_⟩
    rw [h1] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR'.ne') h
  · rintro ⟨rfl, h⟩
    rw [exp_eq_exp_iff.mpr h]

theorem arg_real_mul_exp {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ∃ n : ℤ, Complex.arg (R * Complex.exp (θ * I)) = θ + n * (2 * Real.pi) := by
  have h := Complex.norm_mul_exp_arg_mul_I ((R : ℂ) * Complex.exp (θ * I))
  rw [norm_real_mul_exp hR.le] at h
  exact ((real_mul_exp_eq_iff hR hR).mp h).2

/-- A function of period `π/3` has the period `2π`. -/
theorem periodic_two_pi {F : Type*} {f : ℝ → F} (hf : Function.Periodic f (Real.pi / 3))
    (θ : ℝ) (n : ℤ) : f (θ + n * (2 * Real.pi)) = f θ := by
  have h := hf.int_mul (6 * n) θ
  rwa [show ((6 * n : ℤ) : ℝ) * (Real.pi / 3) = n * (2 * Real.pi) by push_cast; ring] at h

/-! ### The planar region

`annulus rH a` is the region `a ≤ |z| ≤ rH(arg z)`. Its outer edge is the curve
`|z| = rH(arg z)`. If `rH(θ)` is the distance from `0` to the boundary of the hexagon `H` in the
direction `θ`, then this is `H` without the open disc of radius `a`. -/

def annulus (rH : ℝ → ℝ) (a : ℝ) : Set ℂ := {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ rH (Complex.arg z)}

def outerEdge (rH : ℝ → ℝ) : Set ℂ := {z | ‖z‖ = rH (Complex.arg z)}

variable {rH : ℝ → ℝ}

theorem rH_arg (hp : Function.Periodic rH (Real.pi / 3)) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    rH (Complex.arg (R * Complex.exp (θ * I))) = rH θ := by
  obtain ⟨n, hn⟩ := arg_real_mul_exp hR θ
  rw [hn, periodic_two_pi hp]

/-- The region on the ray with direction `θ`. -/
theorem ray_mem_annulus_iff (hp : Function.Periodic rH (Real.pi / 3)) {a R : ℝ} (hR : 0 < R)
    (θ : ℝ) : (R : ℂ) * Complex.exp (θ * I) ∈ annulus rH a ↔ a ≤ R ∧ R ≤ rH θ := by
  change _ ≤ _ ∧ _ ≤ _ ↔ _
  rw [rH_arg hp hR, norm_real_mul_exp hR.le]

theorem ray_mem_outerEdge_iff (hp : Function.Periodic rH (Real.pi / 3)) {R : ℝ} (hR : 0 < R)
    (θ : ℝ) : (R : ℂ) * Complex.exp (θ * I) ∈ outerEdge rH ↔ R = rH θ := by
  change _ = _ ↔ _
  rw [rH_arg hp hR, norm_real_mul_exp hR.le]

/-- If the rays of a set `H` end at the radius `rH`, then the region is `H` without a disc. -/
theorem annulus_eq_sdiff {H : Set ℂ} {a : ℝ}
    (hH : ∀ R : ℝ, 0 ≤ R → ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) ∈ H ↔ R ≤ rH θ) :
    annulus rH a = H \ ball 0 a := by
  ext z
  have h := hH ‖z‖ (norm_nonneg z) (Complex.arg z)
  rw [Complex.norm_mul_exp_arg_mul_I] at h
  rw [Set.mem_sdiff, h, mem_ball_zero_iff, not_lt]
  exact and_comm

/-- If the boundary of `H` meets each ray exactly at the radius `rH`, then it is the outer edge. -/
theorem outerEdge_eq_frontier {H : Set ℂ}
    (hH : ∀ R : ℝ, 0 ≤ R → ∀ θ : ℝ, (R : ℂ) * Complex.exp (θ * I) ∈ frontier H ↔ R = rH θ) :
    outerEdge rH = frontier H := by
  ext z
  have h := hH ‖z‖ (norm_nonneg z) (Complex.arg z)
  rw [Complex.norm_mul_exp_arg_mul_I] at h
  exact h.symm

/-- The region is invariant under the rotation through `-π/3`. -/
theorem rotate_mem_annulus (hp : Function.Periodic rH (Real.pi / 3)) {a : ℝ} (ha : 0 < a) {z : ℂ}
    (hz : z ∈ annulus rH a) : Complex.exp (-(Real.pi / 3) * I) * z ∈ annulus rH a := by
  have hn : 0 < ‖z‖ := ha.trans_le hz.1
  have h1 : Complex.exp (-(Real.pi / 3) * I) * z =
      (‖z‖ : ℂ) * Complex.exp ((Complex.arg z - Real.pi / 3 : ℝ) * I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, ray_mem_annulus_iff hp hn, hp.sub_eq]
  exact hz

/-! ### The profile and its radial function -/

/-- The properties of the radial function `r` that are used for the topology. -/
structure IsProfile (r : ℝ → ℝ → ℝ) (rH : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  zero : ∀ θ, r 0 θ = rH θ
  le : ∀ ρ θ, m ≤ r ρ θ
  of_half_le : ∀ ρ, 1 / 2 ≤ ρ → ∀ θ, r ρ θ = m
  periodic : ∀ ρ, Function.Periodic (r ρ) (Real.pi / 3)
  continuousOn : ContinuousOn (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}
  deriv_le : ∀ ρ, 0 < ρ → ρ < 1 → ∀ θ, DifferentiableAt ℝ (fun t => (1 - t) * r t θ) ρ ∧
    deriv (fun t => (1 - t) * r t θ) ρ ≤ -(m / 2)

/-- The smoothed radial function is a profile. It is also Lipschitz for `ρ ≥ 0` and smooth for
`ρ > 0`. -/
theorem exists_isProfile {L : ℝ≥0} {m : ℝ} (hL : LipschitzWith L rH) (hm0 : 0 < m)
    (hm : ∀ θ, m ≤ rH θ) (hp : Function.Periodic rH (Real.pi / 3)) :
    ∃ r : ℝ → ℝ → ℝ, IsProfile r rH m ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} := by
  obtain ⟨r, h1, h2, h3, h4, ⟨K, h5⟩, h6, h7⟩ := exists_radialProfile hL hm0 hm hp
  exact ⟨r, ⟨hm0, h1, h2, h3, h4, h5.continuousOn, h7⟩, ⟨K, h5⟩, h6⟩

/-- Signed radial coordinate of the polar map. For a positive profile and
0 ≤ ρ ≤ 1 it is the distance from the origin. -/
def radius (r : ℝ → ℝ → ℝ) (ρ θ : ℝ) : ℝ := (1 - ρ) * r ρ θ

/-- The parametrization `g(ρ,θ) = (1-ρ) r(ρ,θ) e^{iθ}`. -/
def polarMap (r : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℂ := (radius r x.1 x.2 : ℂ) * Complex.exp (x.2 * I)

theorem polarMap_apply (r : ℝ → ℝ → ℝ) (ρ θ : ℝ) :
    polarMap r (ρ, θ) = ((1 - ρ) * r ρ θ : ℝ) * Complex.exp (θ * I) := rfl

namespace IsProfile

variable {r : ℝ → ℝ → ℝ} {m η : ℝ}

theorem periodic_edge (h : IsProfile r rH m) : Function.Periodic rH (Real.pi / 3) := fun θ => by
  rw [← h.zero, ← h.zero, h.periodic 0 θ]

theorem le_edge (h : IsProfile r rH m) (θ : ℝ) : m ≤ rH θ := h.zero θ ▸ h.le 0 θ

theorem radius_zero (h : IsProfile r rH m) (θ : ℝ) : radius r 0 θ = rH θ := by
  rw [radius, h.zero, sub_zero, one_mul]

theorem radius_one (θ : ℝ) : radius r 1 θ = 0 := by
  rw [radius, sub_self, zero_mul]

theorem radius_inner (h : IsProfile r rH m) (hη : η < 1 / 2) (θ : ℝ) :
    radius r (1 - η) θ = η * m := by
  rw [radius, h.of_half_le _ (by linarith), sub_sub_cancel]

theorem radius_pos (h : IsProfile r rH m) {ρ : ℝ} (hρ : ρ < 1) (θ : ℝ) : 0 < radius r ρ θ :=
  mul_pos (sub_pos.mpr hρ) (h.pos.trans_le (h.le ρ θ))

theorem radius_periodic (h : IsProfile r rH m) (ρ : ℝ) :
    Function.Periodic (radius r ρ) (Real.pi / 3) := fun θ => by
  rw [radius, h.periodic ρ θ, radius]

theorem continuousOn_radius (h : IsProfile r rH m) :
    ContinuousOn (fun x : ℝ × ℝ => radius r x.1 x.2) {x | 0 ≤ x.1} :=
  ContinuousOn.mul (by fun_prop) h.continuousOn

theorem continuousOn_radius_left (h : IsProfile r rH m) (θ : ℝ) :
    ContinuousOn (fun ρ => radius r ρ θ) (Ici 0) :=
  h.continuousOn_radius.comp (f := fun ρ : ℝ => (ρ, θ)) (by fun_prop) fun _ hρ => hρ

/-- The radial function decreases at least with the rate `m/2`. -/
theorem radius_sub_le (h : IsProfile r rH m) (θ : ℝ) {ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hle : ρ ≤ ρ')
    (hρ' : ρ' ≤ 1) : radius r ρ' θ - radius r ρ θ ≤ -(m / 2) * (ρ' - ρ) := by
  refine (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    ((h.continuousOn_radius_left θ).mono fun t ht => ht.1) ?_ ?_
    ρ ⟨hρ, hle.trans hρ'⟩ ρ' ⟨hρ.trans hle, hρ'⟩ hle
  · intro t ht
    rw [interior_Icc] at ht
    exact (h.deriv_le t ht.1 ht.2 θ).1.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (h.deriv_le t ht.1 ht.2 θ).2

/-- On each ray the radius is strictly decreasing in `ρ`. -/
theorem strictAntiOn_radius (h : IsProfile r rH m) (θ : ℝ) :
    StrictAntiOn (fun ρ => radius r ρ θ) (Icc 0 1) := by
  intro ρ hρ ρ' hρ' hlt
  have h1 := h.radius_sub_le θ hρ.1 hlt.le hρ'.2
  have h2 := mul_pos (half_pos h.pos) (sub_pos.mpr hlt)
  change radius r ρ' θ < radius r ρ θ
  linarith

theorem norm_polarMap (h : IsProfile r rH m) {ρ : ℝ} (hρ : ρ < 1) (θ : ℝ) :
    ‖polarMap r (ρ, θ)‖ = radius r ρ θ :=
  norm_real_mul_exp (h.radius_pos hρ θ).le θ

theorem continuousOn_polarMap (h : IsProfile r rH m) :
    ContinuousOn (polarMap r) {x | 0 ≤ x.1} :=
  (Complex.continuous_ofReal.comp_continuousOn h.continuousOn_radius).mul (by fun_prop)

/-- A rotation through `π/3` is a shift of the angle. -/
theorem polarMap_add (h : IsProfile r rH m) (ρ θ : ℝ) :
    polarMap r (ρ, θ + Real.pi / 3) = Complex.exp ((Real.pi / 3 : ℝ) * I) * polarMap r (ρ, θ) := by
  change (radius r ρ (θ + Real.pi / 3) : ℂ) * Complex.exp ((θ + Real.pi / 3 : ℝ) * I) =
    _ * ((radius r ρ θ : ℂ) * Complex.exp (θ * I))
  rw [h.radius_periodic ρ θ, mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem polarMap_sub (h : IsProfile r rH m) (ρ θ : ℝ) :
    polarMap r (ρ, θ - Real.pi / 3) = Complex.exp (-(Real.pi / 3) * I) * polarMap r (ρ, θ) := by
  have h1 := h.polarMap_add ρ (θ - Real.pi / 3)
  rw [sub_add_cancel] at h1
  rw [h1, ← mul_assoc, ← Complex.exp_add]
  simp

theorem polarMap_add_two_pi (h : IsProfile r rH m) (ρ θ : ℝ) (n : ℤ) :
    polarMap r (ρ, θ + n * (2 * Real.pi)) = polarMap r (ρ, θ) := by
  change (radius r ρ (θ + n * (2 * Real.pi)) : ℂ) *
    Complex.exp ((θ + n * (2 * Real.pi) : ℝ) * I) = (radius r ρ θ : ℂ) * Complex.exp (θ * I)
  rw [periodic_two_pi (h.radius_periodic ρ), exp_eq_exp_iff.mpr ⟨n, rfl⟩]

/-- The coordinates `ρ` and `θ` modulo `2π` are determined by the point. -/
theorem polarMap_eq_iff (h : IsProfile r rH m) {ρ ρ' θ θ' : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (hρ' : ρ' ∈ Ico (0 : ℝ) 1) : polarMap r (ρ, θ) = polarMap r (ρ', θ') ↔
      ρ = ρ' ∧ ∃ n : ℤ, θ = θ' + n * (2 * Real.pi) := by
  constructor
  · intro he
    obtain ⟨h1, n, hn⟩ :=
      (real_mul_exp_eq_iff (h.radius_pos hρ.2 θ) (h.radius_pos hρ'.2 θ')).mp he
    refine ⟨(h.strictAntiOn_radius θ').injOn ⟨hρ.1, hρ.2.le⟩ ⟨hρ'.1, hρ'.2.le⟩ ?_, n, hn⟩
    replace hn : θ = θ' + n * (2 * Real.pi) := hn
    change radius r ρ θ = radius r ρ' θ' at h1
    rw [← h1, hn, periodic_two_pi (h.radius_periodic ρ)]
  · rintro ⟨rfl, n, rfl⟩
    exact h.polarMap_add_two_pi ρ θ' n

/-- On the ray with direction `θ` each radius between `ηm` and `rH(θ)` is attained. -/
theorem exists_radius_eq (h : IsProfile r rH m) (hη : η < 1 / 2) {R θ : ℝ} (h1 : η * m ≤ R)
    (h2 : R ≤ rH θ) : ∃ ρ ∈ Icc 0 (1 - η), radius r ρ θ = R := by
  refine intermediate_value_Icc' (f := fun ρ => radius r ρ θ) (by linarith : (0 : ℝ) ≤ 1 - η)
    ((h.continuousOn_radius_left θ).mono fun t ht => ht.1) ⟨?_, ?_⟩
  · change radius r (1 - η) θ ≤ R
    rwa [h.radius_inner hη]
  · change R ≤ radius r 0 θ
    rwa [h.radius_zero]

/-- `g` maps `0 ≤ ρ ≤ 1 - η` into the region. -/
theorem polarMap_mem (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (1 - η)) (θ : ℝ) : polarMap r (ρ, θ) ∈ annulus rH (η * m) := by
  have hρ1 : ρ < 1 := by linarith [hρ.2]
  refine (ray_mem_annulus_iff h.periodic_edge (h.radius_pos hρ1 θ) θ).mpr ⟨?_, ?_⟩
  · rw [← h.radius_inner hη θ]
    exact (h.strictAntiOn_radius θ).antitoneOn ⟨hρ.1, hρ1.le⟩ ⟨by linarith, by linarith⟩ hρ.2
  · rw [← h.radius_zero θ]
    exact (h.strictAntiOn_radius θ).antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hρ.1, hρ1.le⟩ hρ.1

/-- Every point of the region is `g(ρ,θ)` with `0 ≤ ρ ≤ 1 - η` and `0 ≤ θ ≤ 2π`. -/
theorem exists_polarMap_eq (h : IsProfile r rH m) (hη : η < 1 / 2) {z : ℂ}
    (hz : z ∈ annulus rH (η * m)) :
    ∃ x ∈ Icc 0 (1 - η) ×ˢ Icc 0 (2 * Real.pi), polarMap r x = z := by
  obtain ⟨ρ, hρ, hR⟩ := h.exists_radius_eq hη hz.1 hz.2
  have h1 : polarMap r (ρ, Complex.arg z) = z := by
    change (radius r ρ (Complex.arg z) : ℂ) * _ = z
    rw [hR, Complex.norm_mul_exp_arg_mul_I]
  rcases le_total 0 (Complex.arg z) with h0 | h0
  · exact ⟨(ρ, Complex.arg z), ⟨hρ, h0, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, h1⟩
  · refine ⟨(ρ, Complex.arg z + (1 : ℤ) * (2 * Real.pi)), ⟨hρ, ?_, ?_⟩,
      (h.polarMap_add_two_pi ρ _ 1).trans h1⟩
    · change 0 ≤ Complex.arg z + ((1 : ℤ) : ℝ) * (2 * Real.pi)
      push_cast
      linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · change Complex.arg z + ((1 : ℤ) : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi
      push_cast
      linarith

theorem image_polarMap (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) :
    polarMap r '' (Icc 0 (1 - η) ×ˢ Icc 0 (2 * Real.pi)) = annulus rH (η * m) := by
  refine Subset.antisymm ?_ fun z hz => h.exists_polarMap_eq hη hz
  rintro _ ⟨⟨ρ, θ⟩, hx, rfl⟩
  exact h.polarMap_mem hη0 hη hx.1 θ

theorem isCompact_annulus (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) :
    IsCompact (annulus rH (η * m)) := by
  rw [← h.image_polarMap hη0 hη]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (h.continuousOn_polarMap.mono fun x hx => hx.1.1)

/-- For `0 ≤ ρ < 1` the map `g` parametrizes the whole star-shaped set without the origin. -/
theorem image_polarMap_Ico (h : IsProfile r rH m) :
    polarMap r '' (Ico 0 1 ×ˢ univ) = {z | z ≠ 0 ∧ ‖z‖ ≤ rH (Complex.arg z)} := by
  ext z
  constructor
  · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
    have h0 := h.radius_pos hρ.2 θ
    refine ⟨norm_pos_iff.mp (by rwa [h.norm_polarMap hρ.2]), ?_⟩
    refine ((ray_mem_annulus_iff h.periodic_edge (a := 0) h0 θ).mpr ⟨h0.le, ?_⟩).2
    rw [← h.radius_zero θ]
    exact (h.strictAntiOn_radius θ).antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hρ.1, hρ.2.le⟩ hρ.1
  · rintro ⟨hz, hle⟩
    obtain ⟨ρ, hρ, hR⟩ : ∃ ρ ∈ Icc (0 : ℝ) 1, radius r ρ (Complex.arg z) = ‖z‖ := by
      refine intermediate_value_Icc' (f := fun ρ => radius r ρ (Complex.arg z)) zero_le_one
        ((h.continuousOn_radius_left _).mono fun t ht => ht.1) ⟨?_, ?_⟩
      · change radius r 1 _ ≤ _
        rw [radius_one]; exact norm_nonneg z
      · change _ ≤ radius r 0 _
        rwa [h.radius_zero]
    refine ⟨(ρ, Complex.arg z), ⟨⟨hρ.1, lt_of_le_of_ne hρ.2 ?_⟩, mem_univ _⟩, ?_⟩
    · rintro rfl
      rw [radius_one] at hR
      exact hz (norm_eq_zero.mp hR.symm)
    · change (radius r ρ (Complex.arg z) : ℂ) * _ = z
      rw [hR, Complex.norm_mul_exp_arg_mul_I]

/-- The compact parameter rectangle with the map `g` onto the region. -/
def rectMap (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) :
    ↥(Icc 0 (1 - η) ×ˢ Icc 0 (2 * Real.pi)) → annulus rH (η * m) :=
  fun x => ⟨polarMap r x, h.polarMap_mem hη0 hη x.2.1 _⟩

/-- The region carries the quotient topology of the compact rectangle. -/
theorem isQuotientMap_rectMap (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) :
    Topology.IsQuotientMap (h.rectMap hη0 hη) := by
  have : CompactSpace ↥(Icc 0 (1 - η) ×ˢ Icc 0 (2 * Real.pi)) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous (h.rectMap hη0 hη) :=
    Continuous.subtype_mk (h.continuousOn_polarMap.comp_continuous continuous_subtypeVal
      fun x => x.2.1.1) _
  refine hc.isClosedMap.isQuotientMap hc fun z => ?_
  obtain ⟨x, hx, he⟩ := h.exists_polarMap_eq hη z.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

end IsProfile

/-! ### The inside-out map

Let `k` be continuous and strictly increasing on `[0,R]` with `k(0) = 0` and `k(R) = R`, where
`R = 1 - η`. We define `Φ` on the region by `Φ(g(ρ,θ)) = k(ρ) e^{-iθ}`. -/

structure IsRadialScale (k : ℝ → ℝ) (R : ℝ) : Prop where
  continuousOn : ContinuousOn k (Icc 0 R)
  strictMonoOn : StrictMonoOn k (Icc 0 R)
  zero : k 0 = 0
  right : k R = R

/-- The coordinate `ρ` of a point of the region. -/
def depth (r : ℝ → ℝ → ℝ) (η : ℝ) (z : ℂ) : ℝ :=
  Function.invFunOn (fun ρ => radius r ρ (Complex.arg z)) (Icc 0 (1 - η)) ‖z‖

/-- The inside-out map `Φ`. -/
def insideOut (r : ℝ → ℝ → ℝ) (η : ℝ) (k : ℝ → ℝ) (z : ℂ) : ℂ :=
  (k (depth r η z) : ℂ) * Complex.exp ((-Complex.arg z : ℝ) * I)

namespace IsRadialScale

variable {k : ℝ → ℝ} {R ρ : ℝ}

theorem nonneg (hk : IsRadialScale k R) (hρ : ρ ∈ Icc 0 R) : 0 ≤ k ρ :=
  hk.zero ▸ hk.strictMonoOn.monotoneOn ⟨le_rfl, hρ.1.trans hρ.2⟩ hρ hρ.1

theorem le_right (hk : IsRadialScale k R) (hρ : ρ ∈ Icc 0 R) : k ρ ≤ R :=
  (hk.strictMonoOn.monotoneOn hρ ⟨hρ.1.trans hρ.2, le_rfl⟩ hρ.2).trans_eq hk.right

theorem eq_zero_iff (hk : IsRadialScale k R) (hρ : ρ ∈ Icc 0 R) : k ρ = 0 ↔ ρ = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ hk.zero⟩
  exact hk.strictMonoOn.injOn hρ ⟨le_rfl, hρ.1.trans hρ.2⟩ (h.trans hk.zero.symm)

theorem eq_right_iff (hk : IsRadialScale k R) (hρ : ρ ∈ Icc 0 R) : k ρ = R ↔ ρ = R := by
  refine ⟨fun h => ?_, fun h => h ▸ hk.right⟩
  exact hk.strictMonoOn.injOn hρ ⟨hρ.1.trans hρ.2, le_rfl⟩ (h.trans hk.right.symm)

end IsRadialScale

namespace IsProfile

variable {r : ℝ → ℝ → ℝ} {m η : ℝ} {k : ℝ → ℝ}

theorem depth_polarMap (h : IsProfile r rH m) (hη0 : 0 < η) {ρ : ℝ} (hρ : ρ ∈ Icc 0 (1 - η))
    (θ : ℝ) : depth r η (polarMap r (ρ, θ)) = ρ := by
  have hρ1 : ρ < 1 := by linarith [hρ.2]
  obtain ⟨n, hn⟩ := arg_real_mul_exp (h.radius_pos hρ1 θ) θ
  replace hn : Complex.arg (polarMap r (ρ, θ)) = θ + n * (2 * Real.pi) := hn
  have h1 : radius r ρ (Complex.arg (polarMap r (ρ, θ))) = ‖polarMap r (ρ, θ)‖ := by
    rw [h.norm_polarMap hρ1, hn, periodic_two_pi (h.radius_periodic ρ)]
  have h2 : ∃ t ∈ Icc 0 (1 - η),
      (fun t => radius r t (Complex.arg (polarMap r (ρ, θ)))) t = ‖polarMap r (ρ, θ)‖ :=
    ⟨ρ, hρ, h1⟩
  have h3 := Function.invFunOn_mem h2
  exact (h.strictAntiOn_radius _).injOn ⟨h3.1, by linarith [h3.2]⟩ ⟨hρ.1, hρ1.le⟩
    ((Function.invFunOn_eq h2).trans h1.symm)

/-- The defining formula `Φ(g(ρ,θ)) = k(ρ) e^{-iθ}`. -/
theorem insideOut_polarMap (h : IsProfile r rH m) (hη0 : 0 < η) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (1 - η)) (θ : ℝ) :
    insideOut r η k (polarMap r (ρ, θ)) = (k ρ : ℂ) * Complex.exp ((-θ : ℝ) * I) := by
  obtain ⟨n, hn⟩ := arg_real_mul_exp (h.radius_pos (by linarith [hρ.2] : ρ < 1) θ) θ
  replace hn : Complex.arg (polarMap r (ρ, θ)) = θ + n * (2 * Real.pi) := hn
  rw [insideOut, h.depth_polarMap hη0 hρ, hn]
  congr 1
  exact exp_eq_exp_iff.mpr ⟨-n, by push_cast; ring⟩

theorem norm_insideOut_polarMap (h : IsProfile r rH m) (hη0 : 0 < η)
    (hk : IsRadialScale k (1 - η)) {ρ : ℝ} (hρ : ρ ∈ Icc 0 (1 - η)) (θ : ℝ) :
    ‖insideOut r η k (polarMap r (ρ, θ))‖ = k ρ := by
  rw [h.insideOut_polarMap hη0 hρ, norm_real_mul_exp (hk.nonneg hρ)]

/-- `Φ` is continuous on the region, up to the outer edge. -/
theorem continuousOn_insideOut (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) : ContinuousOn (insideOut r η k) (annulus rH (η * m)) := by
  have h1 : Continuous fun z : annulus rH (η * m) => insideOut r η k z := by
    rw [(h.isQuotientMap_rectMap hη0 hη).continuous_iff]
    have h2 : (fun z : annulus rH (η * m) => insideOut r η k z) ∘ h.rectMap hη0 hη =
        fun x => (k x.1.1 : ℂ) * Complex.exp ((-x.1.2 : ℝ) * I) :=
      funext fun x => h.insideOut_polarMap hη0 x.2.1 _
    rw [h2]
    have h3 : Continuous fun x : ↥(Icc 0 (1 - η) ×ˢ Icc 0 (2 * Real.pi)) => k x.1.1 :=
      hk.continuousOn.comp_continuous (by fun_prop) fun x => x.2.1
    exact (Complex.continuous_ofReal.comp h3).mul (by fun_prop)
  exact continuousOn_iff_continuous_domRestrict.mpr h1

/-- The image of `Φ` is the closed disc of radius `1 - η`. -/
theorem image_insideOut (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) :
    insideOut r η k '' annulus rH (η * m) = closedBall 0 (1 - η) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨⟨ρ, θ⟩, hx, rfl⟩ := h.exists_polarMap_eq hη hz
    rw [mem_closedBall_zero_iff, h.norm_insideOut_polarMap hη0 hk hx.1]
    exact hk.le_right hx.1
  · intro hw
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨ρ, hρ, hw1⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 1 - η)
      hk.continuousOn (show ‖w‖ ∈ Icc (k 0) (k (1 - η)) by
        rw [hk.zero, hk.right]; exact ⟨norm_nonneg w, hw⟩)
    refine ⟨polarMap r (ρ, -Complex.arg w), h.polarMap_mem hη0 hη hρ _, ?_⟩
    rw [h.insideOut_polarMap hη0 hρ, hw1, neg_neg, Complex.norm_mul_exp_arg_mul_I]

/-- `Φ ∘ R = R⁻¹ ∘ Φ` for the rotation `R` through `-π/3`. -/
theorem insideOut_rotate (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) {z : ℂ}
    (hz : z ∈ annulus rH (η * m)) :
    insideOut r η k (Complex.exp (-(Real.pi / 3) * I) * z) =
      Complex.exp ((Real.pi / 3 : ℝ) * I) * insideOut r η k z := by
  obtain ⟨⟨ρ, θ⟩, hx, rfl⟩ := h.exists_polarMap_eq hη hz
  rw [← h.polarMap_sub, h.insideOut_polarMap hη0 hx.1, h.insideOut_polarMap hη0 hx.1,
    mul_left_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `g(ρ,θ)` lies on the outer edge exactly for `ρ = 0`. -/
theorem polarMap_mem_outerEdge_iff (h : IsProfile r rH m) {ρ : ℝ} (hρ : ρ ∈ Ico (0 : ℝ) 1)
    (θ : ℝ) : polarMap r (ρ, θ) ∈ outerEdge rH ↔ ρ = 0 := by
  refine (ray_mem_outerEdge_iff h.periodic_edge (h.radius_pos hρ.2 θ) θ).trans ?_
  rw [← h.radius_zero θ]
  exact (h.strictAntiOn_radius θ).injOn.eq_iff ⟨hρ.1, hρ.2.le⟩ ⟨le_rfl, zero_le_one⟩

/-- `Φ` vanishes exactly on the outer edge. -/
theorem insideOut_eq_zero_iff (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) {z : ℂ} (hz : z ∈ annulus rH (η * m)) :
    insideOut r η k z = 0 ↔ z ∈ outerEdge rH := by
  obtain ⟨⟨ρ, θ⟩, hx, rfl⟩ := h.exists_polarMap_eq hη hz
  rw [← norm_eq_zero, h.norm_insideOut_polarMap hη0 hk hx.1, hk.eq_zero_iff hx.1,
    h.polarMap_mem_outerEdge_iff ⟨hx.1.1, by linarith [hx.1.2]⟩]

/-- `Φ` maps exactly the inner circle to the boundary of the disc. -/
theorem norm_insideOut_eq_iff (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) {z : ℂ} (hz : z ∈ annulus rH (η * m)) :
    ‖insideOut r η k z‖ = 1 - η ↔ ‖z‖ = η * m := by
  obtain ⟨⟨ρ, θ⟩, hx, rfl⟩ := h.exists_polarMap_eq hη hz
  have hρ1 : ρ < 1 := by linarith [hx.1.2]
  rw [h.norm_insideOut_polarMap hη0 hk hx.1, hk.eq_right_iff hx.1, h.norm_polarMap hρ1,
    ← h.radius_inner hη θ]
  exact ((h.strictAntiOn_radius θ).injOn.eq_iff ⟨hx.1.1, hρ1.le⟩
    ⟨by linarith, by linarith⟩).symm

/-- `Φ` is injective outside the outer edge. -/
theorem eq_of_insideOut_eq (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) {z w : ℂ} (hz : z ∈ annulus rH (η * m))
    (hw : w ∈ annulus rH (η * m)) (h0 : insideOut r η k z ≠ 0)
    (he : insideOut r η k z = insideOut r η k w) : z = w := by
  obtain ⟨⟨ρ, θ⟩, hx, rfl⟩ := h.exists_polarMap_eq hη hz
  obtain ⟨⟨ρ', θ'⟩, hx', rfl⟩ := h.exists_polarMap_eq hη hw
  have h1 : 0 < k ρ := by
    rw [← h.norm_insideOut_polarMap hη0 hk hx.1 θ]; exact norm_pos_iff.mpr h0
  have h2 : 0 < k ρ' := by
    rw [← h.norm_insideOut_polarMap hη0 hk hx'.1 θ', ← he]; exact norm_pos_iff.mpr h0
  rw [h.insideOut_polarMap hη0 hx.1, h.insideOut_polarMap hη0 hx'.1,
    real_mul_exp_eq_iff h1 h2] at he
  obtain ⟨h3, n, hn⟩ := he
  refine (h.polarMap_eq_iff ⟨hx.1.1, by linarith [hx.1.2]⟩ ⟨hx'.1.1, by linarith [hx'.1.2]⟩).mpr
    ⟨hk.strictMonoOn.injOn hx.1 hx'.1 h3, -n, ?_⟩
  push_cast
  linarith

theorem injOn_insideOut (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) :
    InjOn (insideOut r η k) (annulus rH (η * m) \ outerEdge rH) := fun _ hz _ hw he =>
  h.eq_of_insideOut_eq hη0 hη hk hz.1 hw.1
    (fun h0 => hz.2 ((h.insideOut_eq_zero_iff hη0 hη hk hz.1).mp h0)) he

/-- `Φ` as a map from the region onto the disc. -/
def discMap (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2) (hk : IsRadialScale k (1 - η)) :
    C(annulus rH (η * m), closedBall (0 : ℂ) (1 - η)) where
  toFun z := ⟨insideOut r η k z, h.image_insideOut hη0 hη hk ▸ mem_image_of_mem _ z.2⟩
  continuous_toFun := Continuous.subtype_mk ((h.continuousOn_insideOut hη0 hη hk).comp_continuous
    continuous_subtypeVal fun z => z.2) _

/-- `Φ` is a homeomorphism from the region without its outer edge onto the disc without its
centre. -/
theorem exists_homeomorph_off_edge (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) :
    ∃ e : {z : annulus rH (η * m) | (z : ℂ) ∉ outerEdge rH} ≃ₜ
        {w : closedBall (0 : ℂ) (1 - η) | (w : ℂ) ≠ 0},
      ∀ z, ((e z : closedBall (0 : ℂ) (1 - η)) : ℂ) = insideOut r η k z := by
  have : CompactSpace (annulus rH (η * m)) :=
    isCompact_iff_compactSpace.mp (h.isCompact_annulus hη0 hη)
  let F := h.discMap hη0 hη hk
  let S : Set (closedBall (0 : ℂ) (1 - η)) := {w | (w : ℂ) ≠ 0}
  have hF : Function.Surjective F := by
    rintro ⟨w, hw⟩
    rw [← h.image_insideOut hη0 hη hk] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    exact ⟨⟨z, hz⟩, rfl⟩
  have hS : {z : annulus rH (η * m) | (z : ℂ) ∉ outerEdge rH} = F ⁻¹' S := by
    ext z
    exact (not_congr (h.insideOut_eq_zero_iff hη0 hη hk z.2)).symm
  have hinj : Function.Injective (S.restrictPreimage F) := fun z w he =>
    Subtype.ext (Subtype.ext (h.eq_of_insideOut_eq hη0 hη hk z.1.2 w.1.2 z.2
      (congrArg (fun x : S => ((x : closedBall (0 : ℂ) (1 - η)) : ℂ)) he)))
  exact ⟨(Homeomorph.setCongr hS).trans (Equiv.toHomeomorphOfContinuousClosed
    (Equiv.ofBijective (S.restrictPreimage F) ⟨hinj, hF.restrictPreimage _⟩)
    F.continuous.restrictPreimage (F.continuous.isClosedMap.restrictPreimage _)), fun _ => rfl⟩

end IsProfile

/-! ### Descent to the fibre

The fibre `F = P ∖ {f < ε}` arises from the region by gluing points of the outer edge. We state
this as a hypothesis on a map `q` from the region onto `F`. It concerns only the source of `Φ`. -/

/-- `q` is a continuous map from the region onto the fibre. It turns the rotation through `-π/3`
into the return map, and it identifies only points of the outer edge with each other. -/
structure IsGluing (rH : ℝ → ℝ) (a ε : ℝ) (q : annulus rH a → Trefoil.fibre (Ici ε)) : Prop where
  continuous : Continuous q
  surjective : Function.Surjective q
  map_rotate : ∀ z w : annulus rH a, (w : ℂ) = Complex.exp (-(Real.pi / 3) * I) * z →
    (q w : ℂ × ℂ) = Trefoil.monodromy (q z)
  eq_or_edge : ∀ z w : annulus rH a, q z = q w →
    z = w ∨ (z : ℂ) ∈ outerEdge rH ∧ (w : ℂ) ∈ outerEdge rH

/-- The map on the fibre that is induced by `Φ`. -/
def fibreMap {a ε : ℝ} {q : annulus rH a → Trefoil.fibre (Ici ε)} (hq : IsGluing rH a ε q)
    (r : ℝ → ℝ → ℝ) (η : ℝ) (k : ℝ → ℝ) (y : Trefoil.fibre (Ici ε)) : ℂ :=
  insideOut r η k (Function.surjInv hq.surjective y : annulus rH a)

namespace IsProfile

variable {r : ℝ → ℝ → ℝ} {m η ε : ℝ} {k : ℝ → ℝ}
  {q : annulus rH (η * m) → Trefoil.fibre (Ici ε)}

/-- `Φ` takes the same value at all points that are glued. -/
theorem fibreMap_apply (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) (hq : IsGluing rH (η * m) ε q) (z : annulus rH (η * m)) :
    fibreMap hq r η k (q z) = insideOut r η k z := by
  rcases hq.eq_or_edge _ z (Function.surjInv_eq hq.surjective (q z)) with h1 | ⟨h1, h2⟩
  · rw [fibreMap, h1]
  · rw [fibreMap, (h.insideOut_eq_zero_iff hη0 hη hk (Subtype.prop _)).mpr h1,
      (h.insideOut_eq_zero_iff hη0 hη hk z.2).mpr h2]

/-- The induced map vanishes exactly on the image of the outer edge. -/
theorem fibreMap_eq_zero_iff (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) (hq : IsGluing rH (η * m) ε q) (y : Trefoil.fibre (Ici ε)) :
    fibreMap hq r η k y = 0 ↔ y ∈ q '' {z | (z : ℂ) ∈ outerEdge rH} := by
  constructor
  · intro h0
    obtain ⟨z, rfl⟩ := hq.surjective y
    rw [h.fibreMap_apply hη0 hη hk hq, h.insideOut_eq_zero_iff hη0 hη hk z.2] at h0
    exact ⟨z, h0, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [h.fibreMap_apply hη0 hη hk hq]
    exact (h.insideOut_eq_zero_iff hη0 hη hk z.2).mpr hz

/-- The induced map has all properties of a fibre map onto the disc of radius `1 - η`. -/
theorem isFibreMap (h : IsProfile r rH m) (hη0 : 0 < η) (hη : η < 1 / 2)
    (hk : IsRadialScale k (1 - η)) (hq : IsGluing rH (η * m) ε q) :
    Trefoil.IsFibreMap (1 - η) (fibreMap hq r η k) := by
  have hcomp : fibreMap hq r η k ∘ q = fun z : annulus rH (η * m) => insideOut r η k z :=
    funext (h.fibreMap_apply hη0 hη hk hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : CompactSpace (annulus rH (η * m)) :=
      isCompact_iff_compactSpace.mp (h.isCompact_annulus hη0 hη)
    rw [(hq.continuous.isClosedMap.isQuotientMap hq.continuous hq.surjective).continuous_iff,
      hcomp]
    exact (h.continuousOn_insideOut hη0 hη hk).comp_continuous continuous_subtypeVal
      fun z => z.2
  · rw [← hq.surjective.range_comp, hcomp, ← h.image_insideOut hη0 hη hk, image_eq_range]
  · intro y
    obtain ⟨z, rfl⟩ := hq.surjective y
    let w : annulus rH (η * m) := ⟨Complex.exp (-(Real.pi / 3) * I) * z,
      rotate_mem_annulus h.periodic_edge (mul_pos hη0 h.pos) z.2⟩
    have h1 : (⟨Trefoil.monodromy (q z), Trefoil.monodromy_mem_fibre.mpr (q z).2⟩ :
        Trefoil.fibre (Ici ε)) = q w := Subtype.ext (hq.map_rotate z w rfl).symm
    rw [h1, h.fibreMap_apply hη0 hη hk hq, h.fibreMap_apply hη0 hη hk hq]
    exact h.insideOut_rotate hη0 hη z.2
  · intro y hy y' _ he
    obtain ⟨z, rfl⟩ := hq.surjective y
    obtain ⟨w, rfl⟩ := hq.surjective y'
    replace hy : fibreMap hq r η k (q z) ≠ 0 := hy
    rw [h.fibreMap_apply hη0 hη hk hq] at hy
    rw [h.fibreMap_apply hη0 hη hk hq, h.fibreMap_apply hη0 hη hk hq] at he
    rw [Subtype.ext (h.eq_of_insideOut_eq hη0 hη hk z.2 w.2 hy he)]

end IsProfile

/-- Proposition 4.1, Step 2, for the exterior `X` of the tube. Let `r_H` be Lipschitz with the
period `π/3` and `r_H ≥ m > 0`, let `0 < η < 1/2`, and let the fibre arise from the region
`ηm ≤ |z| ≤ r_H(arg z)` by a gluing `q` of its outer edge. Then there are a profile `r`, smooth
for `ρ > 0`, and a continuous map `Y` from `X` onto the solid torus with
`Y(flow t q(g(ρ,θ))) = (e^{it/6} k(ρ) e^{-iθ}, e^{it})`. The preimage of the core circle is the
set `Z` that is swept out by the image of the outer edge, and `Y` is a homeomorphism between the
complements of these two sets. -/
theorem exists_exterior_map {L : ℝ≥0} {m η ε : ℝ} {k : ℝ → ℝ} (hL : LipschitzWith L rH)
    (hm0 : 0 < m) (hm : ∀ θ, m ≤ rH θ) (hp : Function.Periodic rH (Real.pi / 3))
    (hη0 : 0 < η) (hη : η < 1 / 2) (hk : IsRadialScale k (1 - η)) (hε : 0 < ε)
    {q : annulus rH (η * m) → Trefoil.fibre (Ici ε)} (hq : IsGluing rH (η * m) ε q) :
    ∃ r : ℝ → ℝ → ℝ, IsProfile r rH m ∧
      (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} ∧
      Trefoil.IsFibreMap (1 - η) (fibreMap hq r η k) ∧
      ∃ (Y : C(Trefoil.region (Ici ε), closedBall (0 : ℂ) (1 - η) × Circle))
        (Z : Set (Trefoil.region (Ici ε))),
        Z = Trefoil.torusMap (Ici ε) '' {p | p.1 ∈ q '' {z | (z : ℂ) ∈ outerEdge rH}} ∧
        (∀ ρ θ t : ℝ, ∀ z : annulus rH (η * m), ρ ∈ Icc 0 (1 - η) → polarMap r (ρ, θ) = z →
          ((Y (Trefoil.cover (Ici ε) (q z, t))).1 : ℂ) =
              Complex.exp ((t / 6 : ℝ) * I) * (k ρ * Complex.exp ((-θ : ℝ) * I)) ∧
            (Y (Trefoil.cover (Ici ε) (q z, t))).2 = Circle.exp t) ∧
        Function.Surjective Y ∧
        Y '' Z = range (fun w : Circle => ((⟨0, mem_closedBall_self (by linarith)⟩, w) :
          closedBall (0 : ℂ) (1 - η) × Circle)) ∧
        Y ⁻¹' Trefoil.core (1 - η) = Z ∧
        ∃ e : (Zᶜ : Set (Trefoil.region (Ici ε))) ≃ₜ
            ((Trefoil.core (1 - η))ᶜ : Set (closedBall (0 : ℂ) (1 - η) × Circle)),
          ∀ x, (e x : closedBall (0 : ℂ) (1 - η) × Circle) = Y x := by
  obtain ⟨r, h, hlip, hsmooth⟩ := exists_isProfile hL hm0 hm hp
  have hΦ := h.isFibreMap hη0 hη hk hq
  obtain ⟨Y, h1, h2, h3, h4, h5⟩ := Trefoil.exists_exterior_map hε (by linarith) hΦ
  refine ⟨r, h, hlip, hsmooth, hΦ, Y, Trefoil.sweep (fibreMap hq r η k), ?_, ?_, h2, h3, h4, h5⟩
  · simp only [Trefoil.sweep, h.fibreMap_eq_zero_iff hη0 hη hk hq]
  · intro ρ θ t z hρ hz
    obtain ⟨h6, h7⟩ := h1 (q z) t
    refine ⟨?_, h7⟩
    rw [h6, h.fibreMap_apply hη0 hη hk hq, ← hz, h.insideOut_polarMap hη0 hρ]

end InsideOut
end Elastic
