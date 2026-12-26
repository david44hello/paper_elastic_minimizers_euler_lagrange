-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.SmoothStraighten
public import Elastic.SphereCoords

/-!
# A smooth shift of the pole of the three-sphere

For small `a > 0` the map `H z = z - a β (2 z)` with the radial cutoff `β` is a smooth
diffeomorphism of the plane. It maps `0` to `-a` and it is the identity where `1 ≤ ‖z‖`.
In the coordinates `(x₁ / ‖x₂‖, x₂ / ‖x₂‖)` it acts on the part `x₂ ≠ 0` of the unit sphere of
`ℂ × ℂ`. On the closed solid torus `‖x₂‖ ≤ ‖x₁‖` the action is the identity, so it extends to a
diffeomorphism of the sphere. It maps `(0, i)` to the normalization of `(-a, i)`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff
namespace Elastic
open SphereCoords Trefoil

/-! ### The shift in the plane -/

/-- A smooth diffeomorphism of the plane that maps `0` to `-a` and is the identity outside the
open unit disc. -/
theorem exists_planar_shift : ∃ H G : ℂ → ℂ, ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
    ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ G ∧ Function.LeftInverse G H ∧ Function.RightInverse G H ∧
    (∀ z, 1 ≤ ‖z‖ → H z = z) ∧ (∀ z, 1 ≤ ‖z‖ → G z = z) ∧ H 0 = -(a : ℂ) := by
  obtain ⟨C, hC⟩ := radialCutoff_lipschitz
  let a : ℝ≥0 := (4 * (C + 1))⁻¹
  have ha : 0 < a := by positivity
  have haC : a * (2 * C) < 1 := by
    rw [← NNReal.coe_lt_coe]
    simp only [a]
    push_cast
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [C.coe_nonneg]
  have ha2 : (a : ℝ) < 1 / 2 := by
    simp only [a]
    push_cast
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [C.coe_nonneg]
  let ψ : ℂ → ℂ := fun z => (-(a : ℝ) * radialCutoff (2 * z) : ℝ)
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (radialCutoff_contDiff.comp (contDiff_const.mul contDiff_id)))
  have hlip : LipschitzWith (a * (2 * C)) ψ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h1 := hC.dist_le_mul (2 * x) (2 * y)
    rw [Real.dist_eq, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_ofNat] at h1
    rw [dist_eq_norm, dist_eq_norm]
    simp only [ψ]
    rw [← Complex.ofReal_sub, Complex.norm_real, ← mul_sub, norm_mul, norm_neg,
      Real.norm_of_nonneg a.coe_nonneg, Real.norm_eq_abs]
    push_cast
    calc (a : ℝ) * |radialCutoff (2 * x) - radialCutoff (2 * y)|
        ≤ a * (C * (2 * ‖x - y‖)) := mul_le_mul_of_nonneg_left h1 a.coe_nonneg
      _ = a * (2 * C) * ‖x - y‖ := by ring
  obtain ⟨G, hG, hl, hr⟩ := exists_contDiff_inverse_of_lipschitz (by simp) haC hψ hlip
  have hid : ∀ z : ℂ, 1 ≤ ‖z‖ → z + ψ z = z := by
    intro z hz
    have h2 : radialCutoff (2 * z) = 0 := by
      apply radialCutoff_eq_zero_of_two_le
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    simp [ψ, h2]
  refine ⟨fun z => z + ψ z, G, a, by exact_mod_cast ha, ha2, contDiff_id.add hψ, hG, hl, hr,
    hid, fun z hz => ?_, ?_⟩
  · have h1 := hl z
    simp only [hid z hz] at h1
    exact h1
  · have h1 : radialCutoff 0 = 1 := radialCutoff_eq_one (by simp)
    simp [ψ, h1]

/-! ### The action on the sphere -/

/-- The first coordinate relative to the length of the second one. -/
def poleCoord (x : Pair) : ℂ := x.1 / (‖x.2‖ : ℂ)

open Classical in
/-- The action of a map of the plane in the coordinates `(x₁ / ‖x₂‖, x₂ / ‖x₂‖)`. -/
def poleAction (H : ℂ → ℂ) (x : Pair) : Pair :=
  if x.2 = 0 then SphereCoords.unit x else SphereCoords.unit (H (poleCoord x), dir x.2)

theorem poleAction_of_ne (H : ℂ → ℂ) {x : Pair} (hx : x.2 ≠ 0) :
    poleAction H x = SphereCoords.unit (H (poleCoord x), dir x.2) := ite_eq_right hx

theorem poleAction_of_eq (H : ℂ → ℂ) {x : Pair} (hx : x.2 = 0) :
    poleAction H x = SphereCoords.unit x := ite_eq_left hx

theorem dir_ne {z : ℂ} (hz : z ≠ 0) : dir z ≠ 0 := by
  intro h
  simpa [h] using dir_norm hz

theorem pair_dir_ne (w : ℂ) {z : ℂ} (hz : z ≠ 0) : ((w, dir z) : Pair) ≠ 0 :=
  fun h => dir_ne hz (congrArg Prod.snd h)

theorem poleCoord_unit {x : Pair} (hx : x ≠ 0) :
    poleCoord (SphereCoords.unit x) = poleCoord x := by
  rw [poleCoord, unit_snd hx, Complex.ofReal_div]
  exact div_div_div_cancel_right₀ (length_ne hx) x.1 _

/-- The coordinates determine the direction of a point. -/
theorem unit_poleCoord {x : Pair} (h2 : x.2 ≠ 0) :
    SphereCoords.unit (poleCoord x, dir x.2) = SphereCoords.unit x := by
  have hn : (‖x.2‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h2
  exact (unit_rescale (y := x) (norm_pos_iff.mpr h2) (pair_dir_ne _ h2)
    (mul_div_cancel₀ _ hn).symm (dir_cancel h2).symm).symm

theorem poleAction_mem (H : ℂ → ℂ) {x : Pair} (hx : x ∈ threeSphere) :
    poleAction H x ∈ threeSphere := by
  by_cases h2 : x.2 = 0
  · rw [poleAction_of_eq H h2]
    exact unit_mem (sphere_ne hx)
  · rw [poleAction_of_ne H h2]
    exact unit_mem (pair_dir_ne _ h2)

/-- A map that is the identity outside the open unit disc acts as the normalization on the solid
torus `‖x₂‖ ≤ ‖x₁‖`. -/
theorem poleAction_eq_unit {H : ℂ → ℂ} (hH : ∀ z, 1 ≤ ‖z‖ → H z = z) {x : Pair}
    (hx : ‖x.2‖ ≤ ‖x.1‖) : poleAction H x = SphereCoords.unit x := by
  by_cases h2 : x.2 = 0
  · exact poleAction_of_eq H h2
  · have h1 : 1 ≤ ‖poleCoord x‖ := by
      rw [poleCoord, norm_div, Complex.norm_real, norm_norm, one_le_div (norm_pos_iff.mpr h2)]
      exact hx
    rw [poleAction_of_ne H h2, hH _ h1, unit_poleCoord h2]

theorem poleAction_leftInv {H G : ℂ → ℂ} (h : Function.LeftInverse G H) {x : Pair}
    (hx : x ∈ threeSphere) : poleAction G (poleAction H x) = x := by
  by_cases h2 : x.2 = 0
  · rw [poleAction_of_eq H h2, unit_sphere hx, poleAction_of_eq G h2, unit_sphere hx]
  · have hne := pair_dir_ne (H (poleCoord x)) h2
    have hc : poleCoord (H (poleCoord x), dir x.2) = H (poleCoord x) := by
      simp [poleCoord, dir_norm h2]
    rw [poleAction_of_ne H h2, poleAction_of_ne G (unit_snd_ne (dir_ne h2)), poleCoord_unit hne,
      dir_unit_snd hne, hc, h, dir_of_unit (dir_norm h2), unit_poleCoord h2, unit_sphere hx]

theorem poleCoord_smooth {x : Pair} (h2 : x.2 ≠ 0) : ContDiffAt ℝ ∞ poleCoord x := by
  have hn : ContDiffAt ℝ ∞ (fun x : Pair => (‖x.2‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_snd.norm ℝ h2)
  unfold poleCoord
  simp only [div_eq_mul_inv]
  exact contDiffAt_fst.mul (hn.inv (by exact_mod_cast norm_ne_zero_iff.mpr h2))

theorem poleAction_smooth {H : ℂ → ℂ} (hH : ContDiff ℝ ∞ H) (hid : ∀ z, 1 ≤ ‖z‖ → H z = z)
    {x : Pair} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (poleAction H) x := by
  by_cases h2 : x.2 = 0
  · have h1 : x.1 ≠ 0 := fun e => hx (Prod.ext e h2)
    have hopen : IsOpen {y : Pair | ‖y.2‖ < ‖y.1‖} := isOpen_lt (by fun_prop) (by fun_prop)
    have hmem : x ∈ {y : Pair | ‖y.2‖ < ‖y.1‖} := by
      change ‖x.2‖ < ‖x.1‖
      rw [h2, norm_zero]
      exact norm_pos_iff.mpr h1
    refine (unit_smooth hx).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact poleAction_eq_unit hid (le_of_lt hy)
  · have hopen : IsOpen {y : Pair | y.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
    have hin : ContDiffAt ℝ ∞ (fun y : Pair => ((H (poleCoord y), dir y.2) : Pair)) x :=
      (hH.contDiffAt.comp x (poleCoord_smooth h2)).prodMk
        ((dir_smooth h2).comp x contDiffAt_snd)
    have hout : ContDiffAt ℝ ∞
        (fun y : Pair => SphereCoords.unit (H (poleCoord y), dir y.2)) x :=
      ContDiffAt.comp x (unit_smooth (pair_dir_ne (H (poleCoord x)) h2)) hin
    refine hout.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds h2] with y hy
    exact poleAction_of_ne H hy

/-! ### The shift of the pole -/

/-- There is a smooth diffeomorphism of the three-sphere that is the identity on the solid torus
`‖x₂‖ ≤ ‖x₁‖` and maps the pole `(0, i)` to the normalization of `(-a, i)`, with
`0 < a < 1 / 2`. -/
theorem exists_pole_shift : ∃ D F : Pair → Pair, ∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
    MapsTo D threeSphere threeSphere ∧ MapsTo F threeSphere threeSphere ∧
    LeftInvOn F D threeSphere ∧ LeftInvOn D F threeSphere ∧
    (∀ x ∈ threeSphere, ContDiffAt ℝ ∞ D x ∧ ContDiffAt ℝ ∞ F x) ∧
    (∀ x ∈ threeSphere, ‖x.2‖ ≤ ‖x.1‖ → D x = x) ∧
    D (0, Complex.I) = SphereCoords.unit (-(a : ℂ), Complex.I) := by
  obtain ⟨H, G, a, ha, ha2, hH, hG, hl, hr, hHid, hGid, h0⟩ := exists_planar_shift
  refine ⟨poleAction H, poleAction G, a, ha, ha2, fun x hx => poleAction_mem H hx,
    fun x hx => poleAction_mem G hx, fun x hx => poleAction_leftInv hl hx,
    fun x hx => poleAction_leftInv hr hx,
    fun x hx => ⟨poleAction_smooth hH hHid (sphere_ne hx), poleAction_smooth hG hGid (sphere_ne hx)⟩,
    fun x hx h => (poleAction_eq_unit hHid h).trans (unit_sphere hx), ?_⟩
  have hc : poleCoord (0, Complex.I) = 0 := by simp [poleCoord]
  rw [poleAction_of_ne H Complex.I_ne_zero, hc, h0, dir_of_unit Complex.norm_I]

end Elastic
