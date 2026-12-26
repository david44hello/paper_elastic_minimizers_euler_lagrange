-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Trefoil

/-! The equianharmonic torus and the affine curve `u² + v³ = 1`.

Let `w = exp (-iπ/3)` and `Λ = ℤ + ℤ w`. Multiplication by `w` permutes `Λ`, so
`g₂ = 0`, `℘ (w z) = w⁻² ℘ z` and `℘' (w z) = w⁻³ ℘' z = -℘' z`. If `c² g₃ = -1` and
`d³ g₃ = 4`, then `z ↦ (c ℘' z, d ℘ z)` maps the punctured torus `(ℂ / Λ) \ {0}` to the
curve, and it carries multiplication by `w` to the return map of the trefoil. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic
namespace Equianharmonic

open scoped PeriodPair

/-! ### The multiplier -/

/-- The multiplier `w` of the rotation through the angle `-π/3`. -/
def root : ℂ := Complex.exp (-(Real.pi / 3) * Complex.I)

theorem root_ne_zero : root ≠ 0 := Complex.exp_ne_zero _

theorem root_im : root.im = -(√3 / 2) := by
  have h : root = Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
    unfold root
    push_cast
    rfl
  rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_three]

theorem root_im_ne_zero : root.im ≠ 0 := by
  rw [root_im]
  exact neg_ne_zero.mpr (by positivity)

theorem root_cube : root ^ 3 = -1 := by
  rw [root, ← Complex.exp_natCast_mul, ← Complex.exp_neg_pi_mul_I]
  congr 1
  push_cast
  ring

theorem root_add_one_ne_zero : root + 1 ≠ 0 := by
  intro h
  apply root_im_ne_zero
  simpa using congrArg Complex.im h

theorem root_sq : root ^ 2 = root - 1 := by
  apply mul_left_cancel₀ root_add_one_ne_zero
  linear_combination root_cube

theorem inv_root_sq :
    (root ^ 2)⁻¹ = Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) := by
  rw [root, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem inv_root_cube : (root ^ 3)⁻¹ = -1 := by
  rw [root_cube]
  norm_num

/-! ### The lattice -/

/-- The triangular pair of periods `1, w`. -/
def periods : PeriodPair where
  ω₁ := 1
  ω₂ := root
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have ht : t = 0 := by
      have him := congrArg Complex.im h
      simpa [root_im_ne_zero] using him
    refine ⟨?_, ht⟩
    simpa [ht] using h

theorem mem_lattice {z : ℂ} :
    z ∈ periods.lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * root = z := by
  rw [PeriodPair.mem_lattice]
  simp [periods]

/-- Multiplication by `w` preserves the lattice. -/
theorem root_mul_mem {z : ℂ} (hz : z ∈ periods.lattice) : root * z ∈ periods.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨-n, m + n, ?_⟩
  push_cast
  linear_combination (-(n : ℂ)) * root_sq

theorem inv_root_mul_mem {z : ℂ} (hz : z ∈ periods.lattice) :
    root⁻¹ * z ∈ periods.lattice := by
  obtain ⟨m, n, rfl⟩ := mem_lattice.mp hz
  refine mem_lattice.mpr ⟨m + n, -m, ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ root_ne_zero]
  push_cast
  linear_combination (-(m : ℂ)) * root_sq

theorem root_mul_mem_iff {z : ℂ} : root * z ∈ periods.lattice ↔ z ∈ periods.lattice := by
  refine ⟨fun h => ?_, root_mul_mem⟩
  simpa [root_ne_zero] using inv_root_mul_mem h

/-- Multiplication by `w` as a permutation of the lattice. -/
def latticeRotation : periods.lattice ≃ periods.lattice where
  toFun l := ⟨root * l, root_mul_mem l.2⟩
  invFun l := ⟨root⁻¹ * l, inv_root_mul_mem l.2⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left₀ root_ne_zero _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left₀ root_ne_zero _)

theorem coe_latticeRotation (l : periods.lattice) :
    (latticeRotation l : ℂ) = root * l := rfl

/-! ### The invariants and the functions `℘`, `℘'` -/

theorem G_eq (n : ℕ) : periods.G n = (root ^ n)⁻¹ * periods.G n := by
  conv_lhs => rw [PeriodPair.G, ← latticeRotation.tsum_eq]
  rw [PeriodPair.G, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [coe_latticeRotation, mul_pow, mul_inv]

theorem G_four : periods.G 4 = 0 := by
  have h := G_eq 4
  rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero 4 root_ne_zero)] at h
  apply (mul_eq_zero.mp (?_ : (root + 1) * periods.G 4 = 0)).resolve_left root_add_one_ne_zero
  linear_combination root * periods.G 4 * root_cube - h

theorem g₂_eq_zero : periods.g₂ = 0 := by
  rw [PeriodPair.g₂, G_four, mul_zero]

theorem weierstrassP_root_mul (z : ℂ) : ℘[periods] (root * z) = (root ^ 2)⁻¹ * ℘[periods] z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← latticeRotation.tsum_eq,
    ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [coe_latticeRotation, ← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div,
    mul_inv, mul_inv, mul_sub]

theorem derivWeierstrassP_root_mul (z : ℂ) :
    ℘'[periods] (root * z) = (root ^ 3)⁻¹ * ℘'[periods] z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, ← latticeRotation.tsum_eq,
    mul_neg, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun l => ?_
  rw [coe_latticeRotation, ← mul_sub, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

theorem derivWeierstrassP_root_mul' (z : ℂ) :
    ℘'[periods] (root * z) = -℘'[periods] z := by
  rw [derivWeierstrassP_root_mul, inv_root_cube, neg_one_mul]

/-- The differential equation of the equianharmonic function. -/
theorem derivWeierstrassP_sq {z : ℂ} (hz : z ∉ periods.lattice) :
    ℘'[periods] z ^ 2 = 4 * ℘[periods] z ^ 3 - periods.g₃ := by
  rw [periods.derivWeierstrassP_sq z hz, g₂_eq_zero, zero_mul, sub_zero]

theorem g₃_ne_zero (hΔ : periods.g₂ ^ 3 - 27 * periods.g₃ ^ 2 ≠ 0) : periods.g₃ ≠ 0 := by
  intro h
  apply hΔ
  rw [g₂_eq_zero, h]
  norm_num

/-! ### The normalized map to the curve -/

/-- The constants of the normalization: `c² g₃ = -1` and `d³ g₃ = 4`. -/
structure Normalization (c d : ℂ) : Prop where
  sq : c ^ 2 * periods.g₃ = -1
  cube : d ^ 3 * periods.g₃ = 4

theorem exists_normalization (hg : periods.g₃ ≠ 0) : ∃ c d : ℂ, Normalization c d := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / periods.g₃) (n := 2) (by norm_num)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (4 / periods.g₃) (n := 3) (by norm_num)
  exact ⟨c, d, by rw [hc, div_mul_cancel₀ _ hg], by rw [hd, div_mul_cancel₀ _ hg]⟩

namespace Normalization

variable {c d : ℂ} (h : Normalization c d)
include h

theorem g₃_ne_zero : periods.g₃ ≠ 0 := by
  intro hg
  simpa [hg] using h.sq

theorem left_ne_zero : c ≠ 0 := by
  rintro rfl
  simpa using h.sq

theorem right_ne_zero : d ≠ 0 := by
  rintro rfl
  simpa using h.cube

theorem relation : 4 * c ^ 2 + d ^ 3 = 0 := by
  apply mul_right_cancel₀ h.g₃_ne_zero
  linear_combination 4 * h.sq + h.cube

end Normalization

/-- The map `z ↦ (c ℘' z, d ℘ z)`. -/
def chart (c d z : ℂ) : ℂ × ℂ := (c * ℘'[periods] z, d * ℘[periods] z)

theorem poly_chart {c d : ℂ} (h : Normalization c d) {z : ℂ} (hz : z ∉ periods.lattice) :
    Trefoil.poly (chart c d z) = 1 := by
  change (c * ℘'[periods] z) ^ 2 + (d * ℘[periods] z) ^ 3 = 1
  linear_combination c ^ 2 * derivWeierstrassP_sq hz + ℘[periods] z ^ 3 * h.relation - h.sq

/-- Multiplication by `w` corresponds to the return map of the trefoil. -/
theorem chart_root_mul (c d z : ℂ) :
    chart c d (root * z) = Trefoil.monodromy (chart c d z) := by
  refine Prod.ext ?_ ?_
  · change c * ℘'[periods] (root * z) = -(c * ℘'[periods] z)
    rw [derivWeierstrassP_root_mul', mul_neg]
  · change d * ℘[periods] (root * z) =
      Complex.exp ((2 * Real.pi / 3 : ℝ) * Complex.I) * (d * ℘[periods] z)
    rw [weierstrassP_root_mul, inv_root_sq]
    ring

theorem chart_add_mem (c d z : ℂ) {l : ℂ} (hl : l ∈ periods.lattice) :
    chart c d (z + l) = chart c d z := by
  unfold chart
  rw [periods.derivWeierstrassP_add_coe z ⟨l, hl⟩, periods.weierstrassP_add_coe z ⟨l, hl⟩]

theorem analyticOnNhd_chart (c d : ℂ) :
    AnalyticOnNhd ℂ (chart c d) (periods.lattice : Set ℂ)ᶜ :=
  (analyticOnNhd_const.mul periods.analyticOnNhd_derivWeierstrassP).prod
    (analyticOnNhd_const.mul periods.analyticOnNhd_weierstrassP)

/-- In the coordinate `z` one has `c dv = d u dz`, so `z` is, up to the factor `d / c`, the
flat coordinate `∫ dv / u` of the curve. -/
theorem hasDerivAt_chart_snd {c d : ℂ} (h : Normalization c d) {z : ℂ}
    (hz : z ∉ periods.lattice) :
    HasDerivAt (fun ζ => (chart c d ζ).2) (d / c * (chart c d z).1) z := by
  have hP : HasDerivAt ℘[periods] (℘'[periods] z) z := by
    rw [← periods.deriv_weierstrassP]
    exact (periods.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  have hc := h.left_ne_zero
  convert! hP.const_mul d using 1
  change d / c * (c * ℘'[periods] z) = d * ℘'[periods] z
  field_simp

/-! ### The punctured torus -/

/-- The hexagonal torus `ℂ / (ℤ + ℤ w)`. -/
abbrev Torus : Type := ℂ ⧸ periods.lattice.toAddSubgroup

/-- The projection of the plane to the torus. -/
def proj (z : ℂ) : Torus := QuotientAddGroup.mk z

theorem proj_surjective : Function.Surjective proj := QuotientAddGroup.mk_surjective

theorem isOpenQuotientMap_proj : IsOpenQuotientMap proj :=
  QuotientAddGroup.isOpenQuotientMap_mk

theorem proj_eq_zero {z : ℂ} : proj z = 0 ↔ z ∈ periods.lattice :=
  QuotientAddGroup.eq_zero_iff z

theorem proj_eq_proj {z z' : ℂ} : proj z = proj z' ↔ z' - z ∈ periods.lattice := by
  rw [sub_eq_neg_add]
  exact QuotientAddGroup.eq

/-- The rotation of the torus induced by multiplication by `w`. -/
def rotation : Torus →+ Torus :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft root) fun _ hz => root_mul_mem hz

theorem rotation_proj (z : ℂ) : rotation (proj z) = proj (root * z) := rfl

theorem continuous_rotation : Continuous rotation := by
  rw [isOpenQuotientMap_proj.isQuotientMap.continuous_iff]
  exact isOpenQuotientMap_proj.continuous.comp (continuous_const_mul root)

theorem rotation_eq_zero {x : Torus} : rotation x = 0 ↔ x = 0 := by
  obtain ⟨z, rfl⟩ := proj_surjective x
  rw [rotation_proj, proj_eq_zero, proj_eq_zero, root_mul_mem_iff]

/-- The torus without the point `0`. -/
abbrev Punctured : Type := {x : Torus // x ≠ 0}

/-- The rotation of the punctured torus. -/
def puncturedRotation : C(Punctured, Punctured) where
  toFun x := ⟨rotation x, rotation_eq_zero.not.mpr x.2⟩
  continuous_toFun := (continuous_rotation.comp continuous_subtypeVal).subtype_mk _

/-- The map induced by `chart` on the torus. Its value at `0` has no meaning. -/
def torusChart (c d : ℂ) (x : Torus) : ℂ × ℂ :=
  Quotient.liftOn' x (chart c d) fun z z' h => by
    have hl : z' - z ∈ periods.lattice := proj_eq_proj.mp (Quotient.sound' h)
    rw [← chart_add_mem c d z hl, add_sub_cancel]

theorem torusChart_proj (c d z : ℂ) : torusChart c d (proj z) = chart c d z := rfl

theorem continuousAt_torusChart (c d : ℂ) {x : Torus} (hx : x ≠ 0) :
    ContinuousAt (torusChart c d) x := by
  obtain ⟨z, rfl⟩ := proj_surjective x
  rw [← isOpenQuotientMap_proj.continuousAt_comp_iff]
  exact (analyticOnNhd_chart c d z (proj_eq_zero.not.mp hx)).continuousAt

theorem torusChart_mem_curve {c d : ℂ} (h : Normalization c d) {x : Torus} (hx : x ≠ 0) :
    torusChart c d x ∈ Trefoil.curve univ := by
  obtain ⟨z, rfl⟩ := proj_surjective x
  exact ⟨poly_chart h (proj_eq_zero.not.mp hx), mem_univ _⟩

theorem torusChart_rotation (c d : ℂ) (x : Torus) :
    torusChart c d (rotation x) = Trefoil.monodromy (torusChart c d x) := by
  obtain ⟨z, rfl⟩ := proj_surjective x
  exact chart_root_mul c d z

/-- The map of the punctured hexagonal torus to the affine curve `u² + v³ = 1`. -/
def toCurve {c d : ℂ} (h : Normalization c d) : C(Punctured, Trefoil.curve univ) where
  toFun x := ⟨torusChart c d x, torusChart_mem_curve h x.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun x => ?_) _
    exact (continuousAt_torusChart c d x.2).comp continuous_subtypeVal.continuousAt

theorem toCurve_proj {c d : ℂ} (h : Normalization c d) (z : ℂ) (hz : proj z ≠ 0) :
    (toCurve h ⟨proj z, hz⟩ : ℂ × ℂ) = (c * ℘'[periods] z, d * ℘[periods] z) := rfl

theorem toCurve_rotation {c d : ℂ} (h : Normalization c d) (x : Punctured) :
    (toCurve h (puncturedRotation x) : ℂ × ℂ) = Trefoil.monodromy (toCurve h x) :=
  torusChart_rotation c d x

/-- Proposition 4.1, Step 1, the equivariant map: if the discriminant of `ℤ + ℤ w` does not
vanish, then for some nonzero constants `c, d` the map `z ↦ (c ℘' z, d ℘ z)` is a continuous
map of the punctured hexagonal torus to the curve `u² + v³ = 1`, and it carries the rotation
through `-π/3` to the return map `(u, v) ↦ (-u, e^{2πi/3} v)`. -/
theorem exists_equivariant_map (hΔ : periods.g₂ ^ 3 - 27 * periods.g₃ ^ 2 ≠ 0) :
    ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      ∃ F : C(Punctured, {x : ℂ × ℂ | x.1 ^ 2 + x.2 ^ 3 = 1}),
        (∀ (z : ℂ) (hz : proj z ≠ 0),
          (F ⟨proj z, hz⟩ : ℂ × ℂ) = (c * ℘'[periods] z, d * ℘[periods] z)) ∧
        ∀ x : Punctured, (F (puncturedRotation x) : ℂ × ℂ) = Trefoil.monodromy (F x) := by
  obtain ⟨c, d, h⟩ := exists_normalization (g₃_ne_zero hΔ)
  rw [← Trefoil.curve_univ]
  exact ⟨c, d, h.left_ne_zero, h.right_ne_zero, toCurve h, toCurve_proj h, toCurve_rotation h⟩

end Equianharmonic
end Elastic
