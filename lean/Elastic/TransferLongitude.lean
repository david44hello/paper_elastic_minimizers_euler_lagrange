-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.NoDisc
public import Elastic.Obstructed

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace Elastic

namespace Trefoil

open Complex (I)

/-- A point of the tube is determined by its phase and by the value of `f`. -/
theorem tube_ext {x y : ℂ × ℂ} (hx : x ∈ tube tubeRadius) (hy : y ∈ tube tubeRadius)
    (hphase : phase x = phase y) (hpoly : poly x = poly y) : x = y := by
  rw [← tubePoint_act_phase le_rfl hx, ← tubePoint_act_phase le_rfl hy, hphase, hpoly]

/-- The flow for the time `t` multiplies the phase by `e^{it/6}`. -/
theorem phase_flow (t : ℝ) (x : ℂ × ℂ) :
    phase (flow t x) = Complex.exp ((t / 6 : ℝ) * I) * phase x := by
  rw [flow_eq_act, phase_act (Complex.norm_exp_ofReal_mul_I _)]

/-- The flow for the time `-arg b` moves the curve `S ∩ {f = b}` to the longitude
`S ∩ {f = |b|}` and turns the phase by `e^{-i arg b/6}`. -/
theorem flow_eq_longitude {b : ℂ} (h0 : 0 < ‖b‖) (hb : ‖b‖ ≤ tubeRadius) {x : ℂ × ℂ}
    (hx : x ∈ threeSphere) (hpoly : poly x = b) (z : Circle)
    (hphase : phase x = Complex.exp ((b.arg / 6 : ℝ) * I) * z) :
    flow (-b.arg) x = longitude h0 hb z := by
  have hval : poly (flow (-b.arg) x) = (‖b‖ : ℂ) := by
    rw [poly_flow, hpoly]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
    rw [mul_left_comm, ← Complex.exp_add]
    simp
  refine tube_ext ⟨flow_mem_threeSphere.mpr hx, ?_⟩ ⟨(longitude h0 hb z).2.1, ?_⟩ ?_ ?_
  · rw [norm_poly_flow, hpoly]; exact hb
  · rw [poly_longitude]; exact norm_ofReal_le h0 hb
  · rw [phase_longitude, phase_flow, hphase, ← mul_assoc, ← Complex.exp_add]
    have h : ((-b.arg / 6 : ℝ) : ℂ) * I + ((b.arg / 6 : ℝ) : ℂ) * I = 0 := by
      push_cast; ring
    rw [h, Complex.exp_zero, one_mul]
  · rw [hval, poly_longitude]

end Trefoil

/-- The real linear map `w ↦ r c w` from the complex plane to the Euclidean plane. -/
def discMap (r : ℝ) (c w : ℂ) : Space 2 := !₂[r * (c * w).re, r * (c * w).im]

theorem continuous_discMap (r : ℝ) (c : ℂ) : Continuous (discMap r c) := by
  unfold discMap
  fun_prop

theorem norm_discMap {r : ℝ} (hr : 0 ≤ r) {c : ℂ} (hc : ‖c‖ = 1) (w : ℂ) :
    ‖discMap r c w‖ = r * ‖w‖ := by
  have h : ‖c * w‖ = ‖w‖ := by rw [norm_mul, hc, one_mul]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← h, Complex.sq_norm,
    Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq]
  simp only [discMap, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The last step of the proof of Proposition 4.1. Let `Θ` map space continuously into the
three-sphere such that the preimage of the trefoil is the image of the core circle. Suppose
that `Θ ∘ g` maps every circle `c(t,r)` of the band to a curve in the tube along which `f` is
constant and the phase turns once. Then no `g(c(t,r))` bounds a disc outside the knot. -/
theorem longitude_transfer {g : Space 3 → Space 3} {Θ : Space 3 → ℂ × ℂ}
    (hΘ : Continuous Θ) (hsphere : ∀ x, Θ x ∈ Trefoil.threeSphere)
    (hknot : Θ ⁻¹' Trefoil.knot = g '' coreCircle)
    (hchart : ∀ t r, (t,r) ∈ closedBand → ∃ a b : ℂ, ‖a‖ = 1 ∧ 0 < ‖b‖ ∧ ‖b‖ ≤ Trefoil.tubeRadius ∧
      ∀ z : Circle,
        Θ (g !₂[r * z.val.re, r * z.val.im, t]) ∈ Trefoil.threeSphere ∧
        Trefoil.phase (Θ (g !₂[r * z.val.re, r * z.val.im, t])) = a * z.val ∧
        Trefoil.poly (Θ (g !₂[r * z.val.re, r * z.val.im, t])) = b) :
    closedLongitude g := by
  rintro t r hbox ⟨σ, hσ, hoff, hbd⟩
  obtain ⟨a, b, ha, hb0, hb, hcurve⟩ := hchart t r hbox
  have hr : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5) hbox.2.1
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  set c : ℂ := Complex.exp ((b.arg / 6 : ℝ) * Complex.I) / a with hcdef
  have hc : ‖c‖ = 1 := by
    rw [hcdef, norm_div, Complex.norm_exp_ofReal_mul_I, ha, div_one]
  have hmaps : MapsTo (discMap r c) (closedBall 0 1) (closedBall 0 r) := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_discMap hr.le hc]
    exact mul_le_of_le_one_right hr.le hw
  refine Trefoil.longitude_no_disc hb0 hb
    (g := fun w => Trefoil.flow (-b.arg) (Θ (σ (discMap r c w)))) ?_ ?_ ?_
  · exact (Trefoil.flowHomeo (-b.arg)).continuous.comp_continuousOn
      (hΘ.comp_continuousOn (hσ.comp (continuous_discMap r c).continuousOn hmaps))
  · intro w hw
    refine ⟨Trefoil.flow_mem_threeSphere.mpr (hsphere _), fun h => ?_⟩
    have h1 : σ (discMap r c w) ∈ Θ ⁻¹' Trefoil.knot := Trefoil.flow_mem_knot.mp h
    rw [hknot] at h1
    exact hoff _ (hmaps hw) h1
  · intro z
    have hcz : ‖c * (z : ℂ)‖ = 1 := by rw [norm_mul, hc, Circle.norm_coe, one_mul]
    have hs : discMap r c z ∈ sphere (0 : Space 2) r := by
      rw [mem_sphere_zero_iff_norm, norm_discMap hr.le hc, Circle.norm_coe, mul_one]
    have hval : σ (discMap r c z) =
        g !₂[r * (c * (z : ℂ)).re, r * (c * (z : ℂ)).im, t] := hbd hs
    obtain ⟨h1, h2, h3⟩ := hcurve ⟨c * (z : ℂ), mem_sphere_zero_iff_norm.mpr hcz⟩
    change Trefoil.flow (-b.arg) (Θ (σ (discMap r c z))) = _
    rw [hval]
    refine Trefoil.flow_eq_longitude hb0 hb h1 h3 z (h2.trans ?_)
    change a * (c * (z : ℂ)) = _
    rw [← mul_assoc, hcdef, mul_div_cancel₀ _ ha0]

end Elastic
