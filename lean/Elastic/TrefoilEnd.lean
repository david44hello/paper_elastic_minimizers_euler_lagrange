-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.TrefoilTube

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ComplexConjugate

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### The part of the fibre in the tube -/

theorem fibre_subset_tube {ε : ℝ} : fibre (Iic ε) ⊆ tube ε :=
  fun _ hx => ⟨hx.1, hx.2.2.2⟩

theorem mem_fibre_of_poly {x : ℂ × ℂ} {r : ℝ} {J : Set ℝ} (hx : x ∈ threeSphere) (hr : 0 < r)
    (hJ : r ∈ J) (h : poly x = r) : x ∈ fibre J := by
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [h, Complex.ofReal_re]; exact hr
  · rw [h, Complex.ofReal_im]
  · rw [h, Complex.norm_real, Real.norm_of_nonneg hr.le]; exact hJ

theorem norm_ofReal_le {r ε : ℝ} (h0 : 0 < r) (h : r ≤ ε) : ‖(r : ℂ)‖ ≤ ε := by
  rwa [Complex.norm_real, Real.norm_of_nonneg h0.le]

theorem tubePoint_act_phase {ε : ℝ} (hε : ε ≤ tubeRadius) {x : ℂ × ℂ} (hx : x ∈ tube ε) :
    tubePoint (act (phase x) knotBase) (poly x) = x :=
  congrArg Subtype.val ((tubeHomeo hε).symm_apply_apply ⟨x, hx⟩)

theorem continuous_tubePoint {ε : ℝ} (hε : ε ≤ tubeRadius) {A : Type*} [TopologicalSpace A]
    {k : A → ℂ × ℂ} {w : A → ℂ} (hk : Continuous k) (hw : Continuous w)
    (hk' : ∀ a, k a ∈ knot) (hw' : ∀ a, ‖w a‖ ≤ ε) :
    Continuous fun a => tubePoint (k a) (w a) :=
  continuous_subtypeVal.comp ((tubeHomeo hε).symm.continuous.comp
    ((hk.subtype_mk hk').prodMk (hw.subtype_mk fun a => mem_closedBall_zero_iff.mpr (hw' a))))

theorem continuous_phase_tube {ε : ℝ} (hε : ε ≤ tubeRadius) :
    Continuous fun x : tube ε => phase x :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_phase (tube_ne_zero hε x.2).1 (tube_ne_zero hε x.2).2).comp
      continuousAt_subtypeVal

theorem tubePoint_mem_fibre {ε r : ℝ} (hε : ε ≤ tubeRadius) {J : Set ℝ} {k : ℂ × ℂ}
    (hk : k ∈ knot) (h0 : 0 < r) (h : r ≤ ε) (hJ : r ∈ J) : tubePoint k r ∈ fibre J :=
  mem_fibre_of_poly (tubePoint_mem hk ((norm_ofReal_le h0 h).trans hε)) h0 hJ
    (poly_tubePoint hk ((norm_ofReal_le h0 h).trans hε))

theorem act_phase_mem_knot {ε : ℝ} (hε : ε ≤ tubeRadius) {x : ℂ × ℂ} (hx : x ∈ tube ε) :
    act (phase x) knotBase ∈ knot :=
  act_mem_knot (norm_phase (tube_ne_zero hε hx).1 (tube_ne_zero hε hx).2) knotBase_mem

/-- `P ∩ N` is the product of the knot and `(0,ε]`, and the second coordinate is `f`. So
`∂F = {f = ε}` is a copy of the knot. -/
def collarHomeo {ε : ℝ} (hε : ε ≤ tubeRadius) : fibre (Iic ε) ≃ₜ knot × Ioc (0 : ℝ) ε where
  toFun x := (⟨act (phase x) knotBase, act_phase_mem_knot hε (fibre_subset_tube x.2)⟩,
    ⟨‖poly x‖, norm_pos_iff.mpr (fibre_subset_region _ x.2).2.1, x.2.2.2.2⟩)
  invFun q := ⟨tubePoint q.1 (q.2 : ℝ),
    tubePoint_mem_fibre hε q.1.2 q.2.2.1 q.2.2.2 q.2.2.2⟩
  left_inv x := by
    ext1
    change tubePoint (act (phase x) knotBase) (‖poly x‖ : ℝ) = x
    rw [← (mem_fibre_iff.mp x.2).2]
    exact tubePoint_act_phase hε (fibre_subset_tube x.2)
  right_inv q := by
    have hw : ‖((q.2 : ℝ) : ℂ)‖ ≤ tubeRadius := (norm_ofReal_le q.2.2.1 q.2.2.2).trans hε
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change act (phase (tubePoint q.1 (q.2 : ℝ))) knotBase = q.1
      rw [phase_tubePoint q.1.2 hw, act_phase_knotBase q.1.2]
    · change ‖poly (tubePoint q.1 (q.2 : ℝ))‖ = q.2
      rw [poly_tubePoint q.1.2 hw, Complex.norm_real, Real.norm_of_nonneg q.2.2.1.le]
  continuous_toFun := by
    have h : Continuous fun x : fibre (Iic ε) => phase x :=
      (continuous_phase_tube hε).comp (continuous_subtypeVal.subtype_mk fun x =>
        fibre_subset_tube x.2)
    exact ((continuous_act.comp (h.prodMk continuous_const)).subtype_mk _).prodMk
      ((continuous_poly.comp continuous_subtypeVal).norm.subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_tubePoint hε
      (continuous_subtypeVal.comp continuous_fst)
      (Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_snd))
      (fun q => q.1.2) fun q => norm_ofReal_le q.2.2.1 q.2.2.2) _

/-- The curve `∂F = S ∩ {f = ε}`, parametrized by the knot. -/
def longitude {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) : C(Circle, fibre univ) where
  toFun z := ⟨tubePoint (act z knotBase) ε,
    tubePoint_mem_fibre hε (act_mem_knot z.norm_coe knotBase_mem) h0 le_rfl (mem_univ _)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_tubePoint hε (by fun_prop)
    continuous_const (fun z => act_mem_knot z.norm_coe knotBase_mem)
    fun _ => norm_ofReal_le h0 le_rfl) _

theorem poly_longitude {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) (z : Circle) :
    poly (longitude h0 hε z) = ε :=
  poly_tubePoint (act_mem_knot z.norm_coe knotBase_mem) ((norm_ofReal_le h0 le_rfl).trans hε)

theorem phase_longitude {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) (z : Circle) :
    phase (longitude h0 hε z) = z := by
  change phase (tubePoint (act z knotBase) ε) = z
  rw [phase_tubePoint (act_mem_knot z.norm_coe knotBase_mem)
    ((norm_ofReal_le h0 le_rfl).trans hε), phase_act z.norm_coe, phase_knotBase, mul_one]

/-- The curve is simple and runs through all of `S ∩ {f = ε}`. -/
theorem range_longitude {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) :
    range (fun z => (longitude h0 hε z : ℂ × ℂ)) = {x | x ∈ threeSphere ∧ poly x = ε} ∧
      Function.Injective (longitude h0 hε) := by
  constructor
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(longitude h0 hε z).2.1, poly_longitude h0 hε z⟩
    · rintro ⟨h1, h2⟩
      have hx : x ∈ tube ε := ⟨h1, by rw [h2]; exact norm_ofReal_le h0 le_rfl⟩
      refine ⟨⟨phase x, mem_sphere_zero_iff_norm.mpr
        (norm_phase (tube_ne_zero hε hx).1 (tube_ne_zero hε hx).2)⟩, ?_⟩
      change tubePoint (act (phase x) knotBase) ε = x
      rw [← h2]
      exact tubePoint_act_phase hε hx
  · intro z z' h
    apply Circle.ext
    rw [← phase_longitude h0 hε z, ← phase_longitude h0 hε z', h]

/-- Each meridian `{k} × {|w| = ε}` of the tube meets each fibre `{arg f = t}` once. -/
theorem meridian_fibre {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) {k : ℂ × ℂ} (hk : k ∈ knot)
    (t : ℝ) : ∃! w : ℂ, ‖w‖ = ε ∧
      poly (tubePoint k w) / (‖poly (tubePoint k w)‖ : ℂ) = Complex.exp (t * I) := by
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hn : ‖(ε : ℂ) * Complex.exp (t * I)‖ = ε := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  refine ⟨ε * Complex.exp (t * I), ⟨hn, ?_⟩, ?_⟩
  · rw [poly_tubePoint hk (hn.le.trans hε), hn, mul_div_cancel_left₀ _ hε0]
  · rintro w ⟨h1, h2⟩
    rw [poly_tubePoint hk (h1.le.trans hε), h1, div_eq_iff hε0] at h2
    rw [h2, mul_comm]

/-! ### The coordinate at the added point of the affine curve -/

/-- The principal square root. -/
def root (w : ℂ) : ℂ := w ^ (2⁻¹ : ℂ)

theorem root_sq (w : ℂ) : root w ^ 2 = w := Complex.cpow_ofNat_inv_pow w 2

theorem mem_slitPlane_one_sub {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  exact Complex.mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])

theorem continuousAt_root {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContinuousAt root w :=
  continuousAt_cpow_const hw

theorem root_re_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (root (1 - w)).re := by
  unfold root
  rw [Complex.cpow_inv_two_re]
  have h1 : w.re < 1 := (Complex.re_le_norm w).trans_lt hw
  have h2 : 0 < (1 - w).re := by simpa using h1
  have h3 := norm_nonneg (1 - w)
  positivity

/-- The punctured unit disc. -/
def punctured : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < 1}

/-- The end `{|v| > 1}` of the affine curve. -/
def curveEnd : Set (ℂ × ℂ) := {y | poly y = 1 ∧ 1 < ‖y.2‖}

/-- The coordinate `v = z⁻²`, `u = i z⁻³ (1 - z⁶)^{1/2}` near the added point. -/
def endMap (z : ℂ) : ℂ × ℂ := (I * z⁻¹ ^ 3 * root (1 - z ^ 6), z⁻¹ ^ 2)

/-- Its inverse. -/
def endInv (y : ℂ × ℂ) : ℂ := I * y.2 * root (1 - y.2⁻¹ ^ 3) / y.1

theorem endMap_mem {z : ℂ} (hz : z ∈ punctured) : endMap z ∈ curveEnd := by
  obtain ⟨h0, h1⟩ := hz
  have h2 : 0 < ‖z‖ := norm_pos_iff.mpr h0
  constructor
  · unfold poly endMap
    simp only [mul_pow, Complex.I_sq, root_sq]
    field_simp
    ring
  · unfold endMap
    rw [norm_pow, norm_inv]
    exact one_lt_pow₀ ((one_lt_inv₀ h2).mpr h1) two_ne_zero

theorem curveEnd_ne_zero {y : ℂ × ℂ} (hy : y ∈ curveEnd) : y.1 ≠ 0 ∧ y.2 ≠ 0 := by
  obtain ⟨h1, h2⟩ := hy
  constructor
  · intro h
    unfold poly at h1
    have h3 : ‖y.2‖ ^ 3 = 1 := by
      rw [← norm_pow]
      have : y.2 ^ 3 = 1 := by simpa [h] using h1
      rw [this, norm_one]
    have h4 : 1 < ‖y.2‖ ^ 3 := one_lt_pow₀ h2 three_ne_zero
    linarith
  · intro h
    rw [h, norm_zero] at h2
    linarith

theorem endInv_sq {y : ℂ × ℂ} (hy : y ∈ curveEnd) : endInv y ^ 2 = y.2⁻¹ := by
  obtain ⟨h1, h2⟩ := curveEnd_ne_zero hy
  have h3 : y.1 ^ 2 + y.2 ^ 3 = 1 := hy.1
  unfold endInv
  rw [div_pow, mul_pow, mul_pow, Complex.I_sq, root_sq]
  field_simp
  linear_combination -h3

theorem endInv_mem {y : ℂ × ℂ} (hy : y ∈ curveEnd) : endInv y ∈ punctured := by
  obtain ⟨h1, h2⟩ := curveEnd_ne_zero hy
  have h3 := endInv_sq hy
  constructor
  · intro h
    rw [h] at h3
    exact inv_ne_zero h2 (by rw [← h3]; simp)
  · have h4 : ‖endInv y‖ ^ 2 < 1 := by
      rw [← norm_pow, h3, norm_inv]
      exact inv_lt_one_of_one_lt₀ hy.2
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4

/-- Near the added point the affine curve is a punctured disc with the coordinate `z`. -/
def endHomeo : punctured ≃ₜ curveEnd where
  toFun z := ⟨endMap z, endMap_mem z.2⟩
  invFun y := ⟨endInv y, endInv_mem y.2⟩
  left_inv z := by
    have h0 := z.2.1
    have h1 : root (1 - (z : ℂ) ^ 6) ≠ 0 := by
      intro h
      have h2 := root_sq (1 - (z : ℂ) ^ 6)
      have h3 := root_re_pos (w := (z : ℂ) ^ 6)
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) z.2.2 (by norm_num))
      rw [h] at h3; simp at h3
    ext1
    change endInv (endMap z) = z
    unfold endInv endMap
    have h2 : ((z : ℂ)⁻¹ ^ 2)⁻¹ ^ 3 = (z : ℂ) ^ 6 := by field_simp
    simp only [h2]
    field_simp
  right_inv y := by
    obtain ⟨h1, h2⟩ := curveEnd_ne_zero y.2
    have h3 := endInv_sq y.2
    have h4 := (endInv_mem y.2).1
    have h5 : endInv y ^ 6 = (y : ℂ × ℂ).2⁻¹ ^ 3 := by rw [← h3]; ring
    ext1
    change endMap (endInv y) = y
    unfold endMap
    ext1
    · simp only [h5]
      have h6 : (endInv y)⁻¹ ^ 3 = (y : ℂ × ℂ).2 * (endInv y)⁻¹ := by
        rw [pow_succ, inv_pow, h3, inv_inv]
      have h7 : root (1 - (y : ℂ × ℂ).2⁻¹ ^ 3) ≠ 0 := by
        intro h
        apply h4
        unfold endInv
        rw [h]; simp
      rw [h6]
      unfold endInv
      generalize root (1 - (y : ℂ × ℂ).2⁻¹ ^ 3) = r at h7 ⊢
      field_simp
    · change (endInv y)⁻¹ ^ 2 = _
      rw [inv_pow, h3, inv_inv]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun z => ?_) _
    have hs : 1 - (z : ℂ) ^ 6 ∈ Complex.slitPlane := mem_slitPlane_one_sub
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) z.2.2 (by norm_num))
    have hi : ContinuousAt (fun z : punctured => (z : ℂ)⁻¹) z :=
      continuousAt_subtypeVal.inv₀ z.2.1
    have hr : ContinuousAt (fun z : punctured => root (1 - (z : ℂ) ^ 6)) z :=
      ContinuousAt.comp (g := root) (continuousAt_root hs) (by fun_prop)
    exact ((continuousAt_const.mul (hi.pow 3)).mul hr).prodMk (hi.pow 2)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.mpr fun y => ?_) _
    obtain ⟨h1, h2⟩ := curveEnd_ne_zero y.2
    have hs : 1 - (y : ℂ × ℂ).2⁻¹ ^ 3 ∈ Complex.slitPlane := mem_slitPlane_one_sub (by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ y.2.2) (by norm_num))
    have hv : ContinuousAt (fun y : curveEnd => (y : ℂ × ℂ).2) y := by fun_prop
    have hu : ContinuousAt (fun y : curveEnd => (y : ℂ × ℂ).1) y := by fun_prop
    have hr : ContinuousAt (fun y : curveEnd => root (1 - (y : ℂ × ℂ).2⁻¹ ^ 3)) y :=
      ContinuousAt.comp (g := root) (continuousAt_root hs)
        (continuousAt_const.sub ((hv.inv₀ h2).pow 3))
    exact ((continuousAt_const.mul hv).mul hr).div hu h1

/-- In the coordinate `z` the return map is `z ↦ e^{-iπ/3} z`. -/
theorem endMap_monodromy (z : ℂ) :
    endMap (Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I) * z) = monodromy (endMap z) := by
  have h3 : (Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I))⁻¹ ^ 3 = -1 := by
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1; push_cast; ring
  have h2 : (Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I))⁻¹ ^ 2 =
      Complex.exp ((2 * Real.pi / 3 : ℝ) * I) := by
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have h6 : (Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * I)) ^ 6 = 1 := by
    have h := congrArg (fun w => (w ^ 2)⁻¹) h3
    simp only [inv_pow, ← pow_mul] at h
    simpa using h
  unfold endMap monodromy
  simp only [mul_inv, mul_pow, h2, h3, h6, one_mul]
  ext1
  · ring
  · rfl

end Trefoil
end Elastic
