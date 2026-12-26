-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- LocalBounds.lean - the source chart in Proposition 4.1, Step 4, is locally bi-Lipschitz.
-- version 0.10 - Product chart, composition with a smooth germ with smooth left inverse.
public import Elastic.Definitions
public import Elastic.GlobalEnergy
public import Elastic.PolarBounds

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff

namespace Elastic

/-! ### The source chart near the singular set

The coordinates `(ρ,θ,τ)` are mapped to `(g(ρ,θ),τ)` by the polar parametrization `g` of the
hexagon, and then into the space by a map `S` that is smooth with a smooth local left inverse
near each point that occurs. The map `g` is bi-Lipschitz on sectors up to the face `ρ = 0`, and
smooth for `ρ > 0`. Germs of class `C¹` are Lipschitz. So `S ∘ (g × id)` is bi-Lipschitz near
each point of the closed box, and of class `C¹` in its interior. -/

/-- The map `(ρ,θ,τ) ↦ (g(ρ,θ),τ)`. -/
def sectorParam (r : ℝ → ℝ → ℝ) (x : Space 3) : ℂ × ℝ := (InsideOut.polarMap r (x 0, x 1), x 2)

/-! ### Coordinates of the Euclidean space -/

theorem abs_coord_sub_le_dist (x y : Space 3) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  rw [dist_eq_norm]
  exact PiLp.norm_apply_le (x - y) i

theorem dist_le_coord_sum (x y : Space 3) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| := by
  have h0 := abs_nonneg (x 0 - y 0)
  have h1 := abs_nonneg (x 1 - y 1)
  have h2 := abs_nonneg (x 2 - y 2)
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq]
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]

/-- Interior points of the box do not lie on the face `ρ = 0`. -/
theorem pos_of_mem_interior_chartBox {R : ℝ} {x : Space 3} (hx : x ∈ interior (chartBox R)) :
    0 < x 0 := by
  let coord : Space 3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have surjective : Function.Surjective coord := fun t =>
    ⟨EuclideanSpace.single 0 t, by simp [coord]⟩
  have image_open : IsOpen (coord '' interior (chartBox R)) :=
    coord.isOpenMap surjective _ isOpen_interior
  have image_subset : coord '' interior (chartBox R) ⊆ Ici 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact (interior_subset hy).1.1
  have mem := interior_maximal image_subset image_open (mem_image_of_mem coord hx)
  rw [interior_Ici] at mem
  exact mem

/-! ### The product chart -/

section Chart

variable {r : ℝ → ℝ → ℝ} {rH : ℝ → ℝ} {m R : ℝ} {K : ℝ≥0}

theorem continuousOn_sectorParam (h : InsideOut.IsProfile r rH m) :
    ContinuousOn (sectorParam r) (chartBox R) := by
  have coords : Continuous fun x : Space 3 => (x 0, x 1) := by fun_prop
  have height : Continuous fun x : Space 3 => x 2 := by fun_prop
  have maps : MapsTo (fun x : Space 3 => (x 0, x 1)) (chartBox R) {x : ℝ × ℝ | 0 ≤ x.1} :=
    fun _ hx => hx.1.1
  exact (h.continuousOn_polarMap.comp coords.continuousOn maps).prodMk height.continuousOn

/-- The product chart satisfies two-sided Lipschitz bounds on the part `|θ - θ₀| ≤ π/3` of the
box, up to the face `ρ = 0`. -/
theorem sectorParam_bounds (h : InsideOut.IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) (hR : R < 1) (θ₀ : ℝ) :
    ∃ L L' : ℝ, 0 ≤ L ∧ 0 < L' ∧
      ∀ y ∈ chartBox R, |y 1 - θ₀| ≤ Real.pi / 3 →
      ∀ z ∈ chartBox R, |z 1 - θ₀| ≤ Real.pi / 3 →
        dist (sectorParam r y) (sectorParam r z) ≤ L * dist y z ∧
        dist y z ≤ L' * dist (sectorParam r y) (sectorParam r z) := by
  obtain ⟨L, L', hL0, hL'0, bounds⟩ := h.exists_bilipschitz hL hR θ₀
  refine ⟨L + 1, 2 * L' + 1, by positivity, by positivity, fun y hy hyθ z hz hzθ => ?_⟩
  obtain ⟨upper, lower⟩ := bounds (y 0, y 1) ⟨hy.1.1, hy.1.2, hyθ⟩ (z 0, z 1)
    ⟨hz.1.1, hz.1.2, hzθ⟩
  have plane_le : dist (y 0, y 1) (z 0, z 1) ≤ dist y z :=
    max_le (abs_coord_sub_le_dist y z 0) (abs_coord_sub_le_dist y z 1)
  have first_le : |y 0 - z 0| ≤ dist (y 0, y 1) (z 0, z 1) := le_max_left _ _
  have second_le : |y 1 - z 1| ≤ dist (y 0, y 1) (z 0, z 1) := le_max_right _ _
  have polar_le : dist (InsideOut.polarMap r (y 0, y 1)) (InsideOut.polarMap r (z 0, z 1)) ≤
      dist (sectorParam r y) (sectorParam r z) := le_max_left _ _
  have height_le : |y 2 - z 2| ≤ dist (sectorParam r y) (sectorParam r z) := le_max_right _ _
  have dist_nonneg' : 0 ≤ dist y z := dist_nonneg
  constructor
  · refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left plane_le hL0
      change dist (InsideOut.polarMap r (y 0, y 1)) (InsideOut.polarMap r (z 0, z 1)) ≤ _
      linarith
    · have := abs_coord_sub_le_dist y z 2
      have := mul_nonneg hL0 dist_nonneg'
      change |y 2 - z 2| ≤ _
      linarith
  · have := mul_le_mul_of_nonneg_left polar_le hL'0.le
    have := dist_le_coord_sum y z
    linarith

/-- The product chart is smooth at points with `ρ > 0`. -/
theorem contDiffAt_sectorParam
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}) {x : Space 3}
    (hx : 0 < x 0) : ContDiffAt ℝ ∞ (sectorParam r) x := by
  have coords : ContDiff ℝ ∞ fun x : Space 3 => (x 0, x 1) := by fun_prop
  have height : ContDiff ℝ ∞ fun x : Space 3 => x 2 := by fun_prop
  have polar : ContDiffAt ℝ ∞ (InsideOut.polarMap r) (x 0, x 1) :=
    InsideOut.IsProfile.contDiffAt_polarMap hS hx
  exact (polar.comp x coords.contDiffAt).prodMk height.contDiffAt

/-! ### Composition with a germ that has a smooth left inverse -/

variable {S : ℂ × ℝ → Space 3}

theorem one_le_smooth : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

/-- Two-sided Lipschitz bounds near a point at which `S` is smooth with a smooth local left
inverse. -/
theorem exists_bilipschitz_germ {p : ℂ × ℝ} (smooth : ContDiffAt ℝ ∞ S p)
    (inverse : ∃ g : Space 3 → ℂ × ℝ, ContDiffAt ℝ ∞ g (S p) ∧ ∀ᶠ q in 𝓝 p, g (S q) = q) :
    ∃ V ∈ 𝓝 p, ∃ M M' : ℝ≥0, ∀ q ∈ V, ∀ q' ∈ V,
      dist (S q) (S q') ≤ M * dist q q' ∧ dist q q' ≤ M' * dist (S q) (S q') := by
  obtain ⟨g, smooth_g, left_inverse⟩ := inverse
  obtain ⟨M, V, hV, lipschitz⟩ := (smooth.of_le one_le_smooth).exists_lipschitzOnWith
  obtain ⟨M', V', hV', lipschitz'⟩ :=
    (smooth_g.of_le one_le_smooth).exists_lipschitzOnWith
  refine ⟨V ∩ (S ⁻¹' V' ∩ {q | g (S q) = q}),
    inter_mem hV (inter_mem (smooth.continuousAt hV') left_inverse), M, M', ?_⟩
  rintro q ⟨hq, hqV', hqg⟩ q' ⟨hq', hq'V', hq'g⟩
  refine ⟨lipschitz.dist_le_mul q hq q' hq', ?_⟩
  have bound := lipschitz'.dist_le_mul (S q) hqV' (S q') hq'V'
  rwa [show g (S q) = q from hqg, show g (S q') = q' from hq'g] at bound

/-- Proposition 4.1, Step 4: the source chart is bi-Lipschitz near each point of the closed box,
including the points of the face `ρ = 0`. -/
theorem locallyBilipschitz_sectorParam (h : InsideOut.IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) (hR : R < 1)
    (smooth : ∀ x ∈ chartBox R, ContDiffAt ℝ ∞ S (sectorParam r x))
    (inverse : ∀ x ∈ chartBox R, ∃ g : Space 3 → ℂ × ℝ,
      ContDiffAt ℝ ∞ g (S (sectorParam r x)) ∧ ∀ᶠ q in 𝓝 (sectorParam r x), g (S q) = q) :
    locallyBilipschitz (S ∘ sectorParam r) (chartBox R) := by
  intro x hx
  obtain ⟨V, hV, M, M', germ⟩ := exists_bilipschitz_germ (smooth x hx) (inverse x hx)
  obtain ⟨L, L', hL0, hL'0, chart⟩ := sectorParam_bounds h hL hR (x 1)
  obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 (continuousOn_sectorParam h x hx hV)
  have strip_open : IsOpen {y : Space 3 | |y 1 - x 1| < Real.pi / 3} :=
    isOpen_lt (by fun_prop) continuous_const
  have hx_strip : |x 1 - x 1| < Real.pi / 3 := by
    rw [sub_self, abs_zero]
    positivity
  refine ⟨O ∩ {y | |y 1 - x 1| < Real.pi / 3}, M * L, L' * (M' + 1), hO.inter strip_open,
    ⟨hxO, hx_strip⟩, by positivity, by positivity, ?_⟩
  rintro y ⟨⟨hyO, hyθ⟩, hy⟩ z ⟨⟨hzO, hzθ⟩, hz⟩
  obtain ⟨upper, lower⟩ := chart y hy (le_of_lt hyθ) z hz (le_of_lt hzθ)
  obtain ⟨upper', lower'⟩ := germ _ (hOV ⟨hyO, hy⟩) _ (hOV ⟨hzO, hz⟩)
  simp only [Function.comp_apply]
  constructor
  · calc
      _ ≤ M * dist (sectorParam r y) (sectorParam r z) := upper'
      _ ≤ M * (L * dist y z) := by gcongr
      _ = _ := by ring
  · have image_nonneg : 0 ≤ dist (S (sectorParam r y)) (S (sectorParam r z)) := dist_nonneg
    calc
      _ ≤ L' * dist (sectorParam r y) (sectorParam r z) := lower
      _ ≤ L' * ((M' + 1) * dist (S (sectorParam r y)) (S (sectorParam r z))) := by
        gcongr
        linarith
      _ = _ := by ring

/-- The source chart is smooth in the interior of the box. -/
theorem contDiffOn_comp_sectorParam
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1})
    (smooth : ∀ x ∈ chartBox R, ContDiffAt ℝ ∞ S (sectorParam r x)) :
    ContDiffOn ℝ ∞ (S ∘ sectorParam r) (interior (chartBox R)) := fun x hx =>
  ((smooth x (interior_subset hx)).comp x
    (contDiffAt_sectorParam hS (pos_of_mem_interior_chartBox hx))).contDiffWithinAt

/-- Proposition 4.1, Step 4: all properties of the source chart that enter the global energy
estimate. The chart is locally bi-Lipschitz on the closed box, of class `C¹` in the interior,
continuous on the box, and its image is compact. -/
theorem sector_chart_regular (hR : R ∈ Ioo (0 : ℝ) 1) (h : InsideOut.IsProfile r rH m)
    (hL : LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1})
    (hS : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1})
    (germ : ∀ x ∈ chartBox R, ContDiffAt ℝ ∞ S (sectorParam r x) ∧
      ∃ g : Space 3 → ℂ × ℝ, ContDiffAt ℝ ∞ g (S (sectorParam r x)) ∧
        ∀ᶠ q in 𝓝 (sectorParam r x), g (S q) = q) :
    locallyBilipschitz (S ∘ sectorParam r) (chartBox R) ∧
      ContDiffOn ℝ 1 (S ∘ sectorParam r) (interior (chartBox R)) ∧
      ContinuousOn (S ∘ sectorParam r) (chartBox R) ∧
      IsCompact ((S ∘ sectorParam r) '' chartBox R) := by
  have bilipschitz := locallyBilipschitz_sectorParam h hL hR.2 (fun x hx => (germ x hx).1)
    fun x hx => (germ x hx).2
  exact ⟨bilipschitz,
    (contDiffOn_comp_sectorParam hS fun x hx => (germ x hx).1).of_le one_le_smooth,
    bilipschitz.continuousOn, (isCompact_chartBox R).image_of_continuousOn bilipschitz.continuousOn⟩

end Chart

end Elastic
