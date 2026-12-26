-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.TrefoilEnd

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ComplexConjugate

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### The boundary of the fibre and the loop around the added point -/

/-- The circle of radius `δ` in the punctured disc, multiplied by a unit-valued map. -/
def ringLoop {A : Type*} [TopologicalSpace A] (a : C(A, ℂ)) (ha : ∀ x, ‖a x‖ = 1) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ < 1) : C(A, punctured) where
  toFun x := ⟨a x * δ, by
    have h2 : ‖a x * δ‖ = δ := by
      rw [norm_mul, ha, one_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact ⟨norm_pos_iff.mp (by rw [h2]; exact h0), by rw [h2]; exact h1⟩⟩
  continuous_toFun := by fun_prop

/-- A map into the punctured disc whose values stay in the half planes centred at the unit
vectors `a` is homotopic to `δa`. -/
theorem homotopic_ringLoop {A : Type*} [TopologicalSpace A] (a : C(A, ℂ)) (ha : ∀ x, ‖a x‖ = 1)
    {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (g : C(A, punctured))
    (hg : ∀ x, 0 < (conj (a x) * (g x : ℂ)).re) : g.Homotopic (ringLoop a ha h0 h1) := by
  let H : unitInterval × A → ℂ := fun p =>
    ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (g p.2 : ℂ) + ((p.1 : ℝ) : ℂ) * (a p.2 * δ)
  have hc : ∀ x, conj (a x) * a x = 1 := fun x => by rw [Complex.conj_mul', ha]; simp
  have hH : ∀ p, H p ∈ punctured := by
    intro p
    have hs0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have hs1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have h2 := (g p.2).2.2
    constructor
    · intro h
      have h3 : conj (a p.2) * H p = ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (conj (a p.2) * g p.2) +
          (((p.1 : ℝ) * δ : ℝ) : ℂ) := by
        simp only [H]
        push_cast
        linear_combination ((p.1 : ℝ) : ℂ) * δ * hc p.2
      have h4 := congrArg Complex.re h3
      rw [h, mul_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re,
        Complex.zero_re] at h4
      have h5 := hg p.2
      rcases hs1.lt_or_eq with h6 | h6
      · have h7 : 0 < (1 - (p.1 : ℝ)) * (conj (a p.2) * (g p.2 : ℂ)).re :=
          mul_pos (by linarith) h5
        have h8 : 0 ≤ (p.1 : ℝ) * δ := by positivity
        linarith
      · rw [h6] at h4; linarith
    · have h3 : ‖H p‖ ≤ (1 - (p.1 : ℝ)) * ‖(g p.2 : ℂ)‖ + (p.1 : ℝ) * δ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul, ha, Complex.norm_real, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_of_nonneg hs0,
          Real.norm_of_nonneg (by linarith : 0 ≤ 1 - (p.1 : ℝ)), one_mul]
      rcases hs1.lt_or_eq with h6 | h6
      · nlinarith
      · rw [h6] at h3; linarith
  refine ⟨⟨⟨fun p => ⟨H p, hH p⟩, by fun_prop⟩, fun x => ?_, fun x => ?_⟩⟩
  · ext1
    change H (0, x) = g x
    simp [H]
  · ext1
    change H (1, x) = a x * δ
    simp [H]

/-- The loops `S ∩ {f = ε}` for different `ε` are homotopic in the fibre. -/
theorem longitude_homotopic {ε ε' : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) (h0' : 0 < ε')
    (hε' : ε' ≤ tubeRadius) : (longitude h0 hε).Homotopic (longitude h0' hε') := by
  let r : unitInterval → ℝ := fun s => (1 - s) * ε + s * ε'
  have hr : ∀ s, 0 < r s ∧ r s ≤ tubeRadius := by
    intro s
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    simp only [r]
    constructor
    · rcases hs1.lt_or_eq with h | h
      · have := mul_pos (by linarith : 0 < 1 - (s : ℝ)) h0
        have := mul_nonneg hs0 h0'.le
        linarith
      · rw [h]; linarith
    · nlinarith
  have hrc : Continuous r := by fun_prop
  refine ⟨⟨⟨fun p => ⟨tubePoint (act p.2 knotBase) (r p.1), tubePoint_mem_fibre le_rfl
    (act_mem_knot p.2.norm_coe knotBase_mem) (hr p.1).1 (hr p.1).2 (mem_univ _)⟩, ?_⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · exact Continuous.subtype_mk (continuous_tubePoint le_rfl (by fun_prop)
      (Complex.continuous_ofReal.comp (hrc.comp continuous_fst))
      (fun p => act_mem_knot p.2.norm_coe knotBase_mem)
      fun p => norm_ofReal_le (hr p.1).1 (hr p.1).2) _
  · ext1
    change tubePoint (act z knotBase) (r 0) = tubePoint (act z knotBase) ε
    simp [r]
  · ext1
    change tubePoint (act z knotBase) (r 1) = tubePoint (act z knotBase) ε'
    simp [r]

/-- The inclusion of the end of the affine curve in the coordinate `z`. -/
def endIncl : C(punctured, curve univ) where
  toFun z := ⟨endMap z, (endMap_mem z.2).1, mem_univ _⟩
  continuous_toFun :=
    (continuous_subtypeVal.comp endHomeo.continuous).subtype_mk _

/-- The unit vectors `i z⁻¹`. -/
def turn : C(Circle, ℂ) := ⟨fun z => I * ((z⁻¹ : Circle) : ℂ), by fun_prop⟩

theorem norm_turn (z : Circle) : ‖turn z‖ = 1 := by
  change ‖I * ((z⁻¹ : Circle) : ℂ)‖ = 1
  rw [norm_mul, Complex.norm_I, Circle.norm_coe, one_mul]

/-- The loop around the added point of the affine curve, on the circle `|z| = δ`. -/
def punctureLoop {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : C(Circle, curve univ) :=
  endIncl.comp (ringLoop turn norm_turn h0 h1)

/-- The loop is `(u,v) = (-(z/δ)³ (1 + (δ/z)⁶)^{1/2}, -(z/δ)²)`. -/
theorem punctureLoop_apply {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (z : Circle) :
    (punctureLoop h0 h1 z : ℂ × ℂ) =
      (-((z : ℂ) / δ) ^ 3 * root (1 + (δ / (z : ℂ)) ^ 6), -((z : ℂ) / δ) ^ 2) := by
  have hz : (z : ℂ) ≠ 0 := z.coe_ne_zero
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hI : I⁻¹ = -I := Complex.inv_I
  have h2 : (I * ((z⁻¹ : Circle) : ℂ) * δ)⁻¹ = -I * ((z : ℂ) / δ) := by
    rw [Circle.coe_inv, mul_inv, mul_inv, hI, inv_inv]; ring
  have h3 : 1 - (I * ((z⁻¹ : Circle) : ℂ) * δ) ^ 6 = 1 + (δ / (z : ℂ)) ^ 6 := by
    rw [Circle.coe_inv]
    have h4 : I ^ 6 = -1 := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Complex.I_sq]; norm_num
    rw [mul_pow, mul_pow, h4, div_pow, inv_pow]
    ring
  change endMap (I * ((z⁻¹ : Circle) : ℂ) * δ) = _
  unfold endMap
  rw [h2, h3]
  have h5 := Complex.I_sq
  ext1
  · change I * (-I * ((z : ℂ) / δ)) ^ 3 * _ = _
    linear_combination (((z : ℂ) / δ) ^ 3 * root (1 + (δ / (z : ℂ)) ^ 6)) * (1 - I ^ 2) * h5
  · change (-I * ((z : ℂ) / δ)) ^ 2 = _
    linear_combination ((z : ℂ) / δ) ^ 2 * h5

/-- The part of the fibre near the knot corresponds to the end of the affine curve. -/
theorem dilate_shrink_mem_curveEnd {x : ℂ × ℂ} (hx : x ∈ fibre univ) (h : ‖poly x‖ ≤ 1 / 8) :
    dilate (shrink x) x ∈ curveEnd := by
  have hr : 0 < ‖poly x‖ := norm_pos_iff.mpr (fibre_subset_region _ hx).2.1
  have h1 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx.1
  have h2 : ‖x.1‖ ^ 2 ≤ ‖poly x‖ + ‖x.2‖ ^ 3 := by
    rw [← norm_pow, ← norm_pow]
    have h3 : x.1 ^ 2 = poly x - x.2 ^ 3 := by unfold poly; ring
    rw [h3]; exact norm_sub_le _ _
  have h3 : ‖poly x‖ < ‖x.2‖ ^ 3 := by
    by_contra h4
    have h5 : ‖x.2‖ ^ 3 ≤ (1 / 2) ^ 3 := by norm_num; linarith
    have h6 : ‖x.2‖ ≤ 1 / 2 :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) three_ne_zero).mp h5
    have h7 : ‖x.2‖ ^ 2 ≤ (1 / 2) ^ 2 := by gcongr
    norm_num at h7
    linarith
  refine ⟨(dilate_shrink_mem hx).1, ?_⟩
  have h4 : ‖(dilate (shrink x) x).2‖ ^ 3 = ‖poly x‖⁻¹ * ‖x.2‖ ^ 3 := by
    unfold dilate
    rw [norm_mul, mul_pow, ← norm_pow, ← pow_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (shrink_pos hx).le, shrink_pow]
  have h5 : 1 < ‖(dilate (shrink x) x).2‖ ^ 3 := by
    rw [h4, inv_mul_eq_div, one_lt_div hr]; exact h3
  by_contra h6
  have h7 := pow_le_one₀ (norm_nonneg _) (not_lt.mp h6) (n := 3)
  linarith

/-- The position of the coordinate `z` relative to the phase. -/
theorem endInv_phase {x : ℂ × ℂ} (hx : x ∈ fibre univ) (h : ‖poly x‖ ≤ 1 / 8) :
    0 < (conj (I * (phase x)⁻¹) * endInv (dilate (shrink x) x)).re := by
  have hy := dilate_shrink_mem_curveEnd hx h
  obtain ⟨h1, h2⟩ := curveEnd_ne_zero hy
  have hl := shrink_pos hx
  set l := shrink x with hldef
  have hu : x.1 ≠ 0 := fun h0 => h1 (by simp [dilate, h0])
  have hv : x.2 ≠ 0 := fun h0 => h2 (by simp [dilate, h0])
  have hp := norm_phase hu hv
  have hp0 : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; exact one_ne_zero)
  have hpc : conj (phase x)⁻¹ = phase x := by
    rw [map_inv₀]
    exact inv_eq_of_mul_eq_one_right (by rw [Complex.conj_mul', hp]; simp)
  have hnu : 0 < ‖x.1‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖x.2‖ := norm_pos_iff.mpr hv
  have h3 : phase x * (dilate l x).2 / (dilate l x).1 =
      ((‖x.2‖ / (l * ‖x.1‖) : ℝ) : ℂ) := by
    have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have h4 := Complex.conj_mul' x.2
    have h5 : (‖x.1‖ : ℂ) ≠ 0 := by exact_mod_cast hnu.ne'
    have h6 : (‖x.2‖ : ℂ) ≠ 0 := by exact_mod_cast hnv.ne'
    unfold phase dilate
    rw [norm_mul, Complex.norm_conj]
    push_cast
    field_simp
    linear_combination h4
  have h4 : conj (I * (phase x)⁻¹) * endInv (dilate l x) =
      ((‖x.2‖ / (l * ‖x.1‖) : ℝ) : ℂ) * root (1 - (dilate l x).2⁻¹ ^ 3) := by
    rw [← h3, map_mul, hpc, Complex.conj_I]
    unfold endInv
    have h5 := Complex.I_sq
    linear_combination (-(phase x) * (dilate l x).2 * root (1 - (dilate l x).2⁻¹ ^ 3) /
      (dilate l x).1) * h5
  rw [h4, Complex.re_ofReal_mul]
  refine mul_pos (by positivity) (root_re_pos ?_)
  rw [norm_pow, norm_inv]
  exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hy.2) three_ne_zero

/-- The identification of the positive fibre with the affine curve as a continuous map. -/
def radialMap : C(fibre univ, curve univ) := ⟨radialHomeo univ, (radialHomeo univ).continuous⟩

/-- Under the identification of the positive fibre with the affine curve, the boundary
`∂F = S ∩ {f = ε}` of the fibre is homotopic to the loop around the added point. -/
theorem longitude_homotopic_punctureLoop {ε δ : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (radialMap.comp (longitude h0 hε)).Homotopic (punctureLoop hδ0 hδ1) := by
  have h1 : 0 < min tubeRadius (1 / 8) := lt_min tubeRadius_pos (by norm_num)
  have h2 : min tubeRadius (1 / 8) ≤ tubeRadius := min_le_left _ _
  refine ((ContinuousMap.Homotopic.refl _).comp (longitude_homotopic h0 hε h1 h2)).trans ?_
  set γ := longitude h1 h2 with hγ
  have hsmall : ∀ z, ‖poly (γ z)‖ ≤ 1 / 8 := fun z => by
    rw [hγ, poly_longitude]; exact norm_ofReal_le h1 (min_le_right _ _)
  have hmem : ∀ z, (radialHomeo univ (γ z) : ℂ × ℂ) ∈ curveEnd := fun z =>
    dilate_shrink_mem_curveEnd (γ z).2 (hsmall z)
  let g : C(Circle, punctured) := ⟨fun z => endHomeo.symm ⟨radialHomeo univ (γ z), hmem z⟩,
    endHomeo.symm.continuous.comp ((continuous_subtypeVal.comp
      ((radialHomeo univ).continuous.comp γ.continuous)).subtype_mk _)⟩
  have hg : ∀ z, 0 < (conj (turn z) * (g z : ℂ)).re := by
    intro z
    have h3 := endInv_phase (γ z).2 (hsmall z)
    have h4 : phase (γ z) = z := phase_longitude h1 h2 z
    rw [h4] at h3
    exact h3
  have h3 := (ContinuousMap.Homotopic.refl endIncl).comp
    (homotopic_ringLoop turn norm_turn hδ0 hδ1 g hg)
  have h4 : radialMap.comp γ = endIncl.comp g := by
    ext1 z
    ext1
    exact (congrArg Subtype.val
      (endHomeo.apply_symm_apply ⟨radialHomeo univ (γ z), hmem z⟩)).symm
  rw [h4]
  exact h3

/-- If the loop `∂F` is contractible in `S ∖ K`, then the loop around the added point is
contractible in the affine curve `u² + v³ = 1`. -/
theorem punctureLoop_nullhomotopic {ε δ : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (h : ((fibreIncl univ).comp (longitude h0 hε)).Nullhomotopic) :
    (punctureLoop hδ0 hδ1).Nullhomotopic := by
  obtain ⟨y, hy⟩ := (nullhomotopic_in_fibre _ h).comp_right radialMap
  exact ⟨y, (longitude_homotopic_punctureLoop h0 hε hδ0 hδ1).symm.trans hy⟩

/-- If `∂F` bounds a disc in `S ∖ K`, then the loop around the added point is contractible in
the affine curve `u² + v³ = 1`. -/
theorem punctureLoop_nullhomotopic_of_disc {ε δ : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {g : ℂ → ℂ × ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hm : MapsTo g (closedBall 0 1) (threeSphere \ knot))
    (hb : ∀ z : Circle, g z = longitude h0 hε z) : (punctureLoop hδ0 hδ1).Nullhomotopic := by
  rw [← region_univ] at hm
  refine punctureLoop_nullhomotopic h0 hε hδ0 hδ1 ⟨⟨g 0, hm (by simp)⟩, ?_⟩
  have hball : ∀ p : unitInterval × Circle,
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun p => by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [p.1.2.2])]
    linarith [p.1.2.1]
  refine ⟨⟨⟨fun p => ⟨g (((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ)), hm (hball p)⟩, ?_⟩,
    fun z => ?_, fun z => ?_⟩⟩
  · exact (hg.comp_continuous (by fun_prop) hball).subtype_mk _
  · ext1
    change g (((1 - (0 : ℝ) : ℝ) : ℂ) * (z : ℂ)) = longitude h0 hε z
    rw [← hb]; simp
  · ext1
    change g (((1 - (1 : ℝ) : ℝ) : ℂ) * (z : ℂ)) = g 0
    simp

end Trefoil
end Elastic
