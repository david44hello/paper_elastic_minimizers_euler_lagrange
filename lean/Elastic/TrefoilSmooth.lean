-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.TrefoilLongitude

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ComplexConjugate ContDiff

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### Smoothness

The identifications of the previous sections are restrictions of maps that are smooth on open
subsets of the ambient linear spaces, and the same holds for their inverses. -/

theorem contDiff_poly : ContDiff ℝ ∞ poly := by unfold poly; fun_prop

theorem contDiff_flow : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => flow q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => ((q.1 / 2 : ℝ) : ℂ) * I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const 2)).mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => ((q.1 / 3 : ℝ) : ℂ) * I :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.div_const 3)).mul contDiff_const
  exact (h1.cexp.mul (contDiff_fst.comp contDiff_snd)).prodMk
    (h2.cexp.mul (contDiff_snd.comp contDiff_snd))

theorem contDiff_act : ContDiff ℝ ∞ fun q : ℂ × (ℂ × ℂ) => act q.1 q.2 := by
  unfold act; fun_prop

theorem contDiff_dilate : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => dilate q.1 q.2 :=
  contDiff_act.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-! #### The trivializations over arcs -/

/-- An open set of `ℂ²` that meets the sphere in the domain of the trivialization. -/
def arcDomain (t₀ : ℝ) : Set (ℂ × ℂ) := {x | Complex.exp (-t₀ * I) * poly x ∈ Complex.slitPlane}

theorem isOpen_arcDomain (t₀ : ℝ) : IsOpen (arcDomain t₀) :=
  Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous fun x =>
    Complex.exp (-t₀ * I) * poly x)

theorem arc_eq (t₀ : ℝ) : arc univ t₀ = threeSphere ∩ arcDomain t₀ := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, fun h0 => Complex.slitPlane_ne_zero h.2 (by rw [h0, mul_zero]),
      mem_univ _⟩, h.2⟩

theorem contDiffAt_arcAngle {t₀ : ℝ} {x : ℂ × ℂ} (hx : x ∈ arcDomain t₀) :
    ContDiffAt ℝ ∞ (arcAngle t₀) x := by
  have h1 : ContDiffAt ℝ ∞ Complex.log (Complex.exp (-t₀ * I) * poly x) :=
    (Complex.contDiffAt_log hx).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ ∞ (fun x => Complex.exp (-t₀ * I) * poly x) x :=
    (contDiff_const.mul contDiff_poly).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x => (Complex.log (Complex.exp (-t₀ * I) * poly x)).im) x :=
    ContDiffAt.comp (g := Complex.imCLM) x Complex.imCLM.contDiff.contDiffAt
      (ContDiffAt.comp (g := Complex.log) x h1 h2)
  have h4 : arcAngle t₀ =
      fun x => t₀ + (Complex.log (Complex.exp (-t₀ * I) * poly x)).im := by
    funext x; rw [Complex.log_im]; rfl
  rw [h4]
  exact contDiffAt_const.add h3

/-- The trivialization `arcHomeo` over an arc is a diffeomorphism. -/
theorem arc_smooth (t₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun x => (flow (-arcAngle t₀ x) x, arcAngle t₀ x)) (arcDomain t₀) ∧
      ContDiff ℝ ∞ fun q : (ℂ × ℂ) × ℝ => flow q.2 q.1 := by
  refine ⟨fun x hx => ContDiffAt.contDiffWithinAt ?_, contDiff_flow.comp
    (contDiff_snd.prodMk contDiff_fst)⟩
  have h := contDiffAt_arcAngle hx
  exact (contDiff_flow.contDiffAt.comp x (h.neg.prodMk contDiffAt_id)).prodMk h

/-! #### The scaling -/

theorem contDiffAt_shrink {x : ℂ × ℂ} (hx : poly x ≠ 0) : ContDiffAt ℝ ∞ shrink x :=
  ((contDiff_poly.contDiffAt).norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem contDiff_sqNorm : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => sqNorm q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => ‖q.2.1‖ ^ 2 :=
    (contDiff_fst.comp contDiff_snd).norm_sq ℝ
  have h2 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => ‖q.2.2‖ ^ 2 :=
    (contDiff_snd.comp contDiff_snd).norm_sq ℝ
  exact ((contDiff_fst.pow 6).mul h1).add ((contDiff_fst.pow 4).mul h2)

/-- The scaling factor is a smooth function on `ℂ² ∖ {0}`. -/
theorem contDiffAt_scale {x : ℂ × ℂ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ scale x := by
  obtain ⟨hl, hs⟩ := scale_spec hx
  let Φ : ℝ × (ℂ × ℂ) → ℝ × (ℂ × ℂ) := fun q => (sqNorm q.1 q.2, q.2)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_sqNorm.prodMk contDiff_snd
  let L := fderiv ℝ (fun q : ℝ × (ℂ × ℂ) => sqNorm q.1 q.2) (scale x, x)
  have hL : HasFDerivAt (fun q : ℝ × (ℂ × ℂ) => sqNorm q.1 q.2) L (scale x, x) :=
    (contDiff_sqNorm.differentiable (by simp)).differentiableAt.hasFDerivAt
  let c := L (1, 0)
  have hc : c = 6 * scale x ^ 5 * ‖x.1‖ ^ 2 + 4 * scale x ^ 3 * ‖x.2‖ ^ 2 := by
    have h1 : HasDerivAt (fun l : ℝ => (l, x)) ((1 : ℝ), (0 : ℂ × ℂ)) (scale x) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 : HasDerivAt (fun l : ℝ => sqNorm l x) c (scale x) :=
      HasFDerivAt.comp_hasDerivAt (f := fun l : ℝ => (l, x)) (scale x) hL h1
    have h3 : HasDerivAt (fun l : ℝ => sqNorm l x)
        (6 * scale x ^ 5 * ‖x.1‖ ^ 2 + 4 * scale x ^ 3 * ‖x.2‖ ^ 2) (scale x) := by
      have h4 := ((hasDerivAt_pow 6 (scale x)).mul_const (‖x.1‖ ^ 2)).add
        ((hasDerivAt_pow 4 (scale x)).mul_const (‖x.2‖ ^ 2))
      exact h4.congr_deriv (by norm_num)
    exact h2.unique h3
  have hc0 : c ≠ 0 := by
    rw [hc]
    by_cases h1 : x.1 = 0
    · have h2 : x.2 ≠ 0 := fun h2 => hx (Prod.ext h1 h2)
      have h3 : 0 < 4 * scale x ^ 3 * ‖x.2‖ ^ 2 := by positivity
      have h4 : 0 ≤ 6 * scale x ^ 5 * ‖x.1‖ ^ 2 := by positivity
      linarith
    · have h3 : 0 < 6 * scale x ^ 5 * ‖x.1‖ ^ 2 := by positivity
      have h4 : 0 ≤ 4 * scale x ^ 3 * ‖x.2‖ ^ 2 := by positivity
      linarith
  have hsplit : ∀ q : ℝ × (ℂ × ℂ), L q = q.1 * c + L (0, q.2) := by
    intro q
    have h1 : q = q.1 • ((1 : ℝ), (0 : ℂ × ℂ)) + (0, q.2) := by ext <;> simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, smul_eq_mul]
  let M : (ℝ × (ℂ × ℂ)) →L[ℝ] ℝ × (ℂ × ℂ) := L.prod (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
  let N : (ℝ × (ℂ × ℂ)) →L[ℝ] ℝ × (ℂ × ℂ) :=
    (c⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℂ) -
      (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ))).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ)))).prod (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))
  let E : (ℝ × (ℂ × ℂ)) ≃L[ℝ] ℝ × (ℂ × ℂ) :=
    ContinuousLinearEquiv.ofContinuousLinearMap M N
      (ContinuousLinearMap.ext fun q => by
        change (L (c⁻¹ * (q.1 - L (0, q.2)), q.2), q.2) = q
        rw [hsplit]
        ext1
        · change c⁻¹ * (q.1 - L (0, q.2)) * c + L (0, q.2) = q.1
          field_simp; ring
        · rfl)
      (ContinuousLinearMap.ext fun q => by
        change (c⁻¹ * (L q - L (0, q.2)), q.2) = q
        rw [hsplit]
        ext1
        · change c⁻¹ * (q.1 * c + L (0, q.2) - L (0, q.2)) = q.1
          field_simp; ring
        · rfl)
  have hE : HasFDerivAt Φ (E : (ℝ × (ℂ × ℂ)) →L[ℝ] ℝ × (ℂ × ℂ)) (scale x, x) :=
    hL.prodMk hasFDerivAt_snd
  let e := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hE (by simp)
  have hsrc : (scale x, x) ∈ e.source :=
    hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hE (by simp)
  have he : ∀ q, e q = Φ q := fun q => rfl
  have hval : Φ (scale x, x) = (1, x) := by simp only [Φ, hs]
  have htar : ((1 : ℝ), x) ∈ e.target := by
    have h := e.map_source hsrc
    rwa [he, hval] at h
  have hsymm : e.symm (1, x) = (scale x, x) := by
    have h := e.left_inv hsrc
    rwa [he, hval] at h
  have h1 : ContDiffAt ℝ ∞ e.symm (1, x) := by
    refine e.contDiffAt_symm (f₀' := E) htar ?_ ?_
    · rw [hsymm]; exact hE
    · exact hΦ.contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => (e.symm (1, y)).1) x :=
    contDiffAt_fst.comp x (h1.comp x (contDiffAt_const.prodMk contDiffAt_id))
  refine h2.congr_of_eventuallyEq ?_
  have h3 : ContinuousAt (fun y => (scale y, y)) x := (continuousAt_scale hx).prodMk continuousAt_id
  filter_upwards [h3.preimage_mem_nhds (e.open_source.mem_nhds hsrc), isOpen_ne.mem_nhds hx]
    with y hy hy0
  have h4 := e.left_inv hy
  have h5 : e (scale y, y) = (1, y) := by
    rw [he]; simp only [Φ, (scale_spec hy0).2]
  rw [h5] at h4
  rw [h4]

/-- The identification `radialHomeo` of the fibre with the affine curve is a diffeomorphism. -/
theorem radial_smooth :
    ContDiffOn ℝ ∞ (fun x => dilate (shrink x) x) {x | poly x ≠ 0} ∧
      ContDiffOn ℝ ∞ (fun x => dilate (scale x) x) {x | x ≠ 0} :=
  ⟨fun _ hx => (contDiff_dilate.contDiffAt.comp _
      ((contDiffAt_shrink hx).prodMk contDiffAt_id)).contDiffWithinAt,
    fun _ hx => (contDiff_dilate.contDiffAt.comp _
      ((contDiffAt_scale hx).prodMk contDiffAt_id)).contDiffWithinAt⟩

/-! #### The tube -/

theorem contDiffAt_phase {x : ℂ × ℂ} (h1 : x.1 ≠ 0) (h2 : x.2 ≠ 0) : ContDiffAt ℝ ∞ phase x := by
  have h : x.1 * conj x.2 ≠ 0 := mul_ne_zero h1 ((map_ne_zero _).mpr h2)
  have hc : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => x.1 * conj x.2) x :=
    (contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => ((‖x.1 * conj x.2‖ : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hc.norm ℝ h)
  have h3 : phase = fun x : ℂ × ℂ => x.1 * conj x.2 * ((‖x.1 * conj x.2‖ : ℝ) : ℂ)⁻¹ := by
    funext x; exact div_eq_mul_inv _ _
  rw [h3]
  exact hc.mul (hn.inv (by exact_mod_cast norm_ne_zero_iff.mpr h))

theorem contDiffAt_lift {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) : ContDiffAt ℝ ∞ lift v := by
  have hid : ContDiffAt ℝ ∞ (fun v : ℂ => v) v := contDiffAt_id
  have hn := hid.norm ℝ h0
  have h2 : (1 : ℝ) - ‖v‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg v]
  have h3 : ContDiffAt ℝ ∞ (fun v : ℂ => √(1 - ‖v‖ ^ 2) / ‖v‖) v :=
    ((contDiffAt_const.sub (hn.pow 2)).sqrt h2).div hn (norm_ne_zero_iff.mpr h0)
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp v h3).mul hid).prodMk hid

/-- The ambient formulas for `tubeHomeo` and its inverse are smooth at
every point of their respective closed domains. -/
theorem tube_smooth :
    (∀ x ∈ tube tubeRadius,
      ContDiffAt ℝ ∞ (fun x => (act (phase x) knotBase, poly x)) x) ∧
    ∀ k ∈ knot, ∀ w : ℂ, ‖w‖ ≤ tubeRadius →
      ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ => tubePoint q.1 q.2) (k, w) := by
  constructor
  · intro x hx
    obtain ⟨h1, h2⟩ := tube_ne_zero le_rfl hx
    exact (contDiff_act.contDiffAt.comp x
      ((contDiffAt_phase h1 h2).prodMk contDiffAt_const)).prodMk contDiff_poly.contDiffAt
  · intro k hk w hw
    obtain ⟨h1, h2⟩ := knot_ne_zero hk
    have h0 : phase k ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase h1 h2]; exact one_ne_zero)
    have hw' : ‖(phase k)⁻¹ ^ 6 * w‖ ≤ tubeRadius := by rwa [norm_twist hk]
    have hp : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ => phase q.1) (k, w) :=
      ContDiffAt.comp (g := phase) (k, w) (contDiffAt_phase h1 h2) contDiffAt_fst
    have ha : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ => (phase q.1)⁻¹ ^ 6 * q.2) (k, w) :=
      ((hp.inv h0).pow 6).mul contDiffAt_snd
    have hs : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ => sliceInv ((phase q.1)⁻¹ ^ 6 * q.2)) (k, w) :=
      ContDiffAt.comp (g := sliceInv) (k, w) (contDiffAt_sliceInv hw') ha
    have hl : ContDiffAt ℝ ∞ (fun q : (ℂ × ℂ) × ℂ =>
        lift (sliceInv ((phase q.1)⁻¹ ^ 6 * q.2))) (k, w) :=
      ContDiffAt.comp (g := lift) (k, w)
        (contDiffAt_lift (sliceInv_spec hw').1 (sliceInv_spec hw').2.1) hs
    exact contDiff_act.contDiffAt.comp (k, w) (hp.prodMk hl)

/-! #### The coordinate at the added point -/

theorem contDiffAt_root {w : ℂ} (hw : w ∈ Complex.slitPlane) : ContDiffAt ℝ ∞ root w := by
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => Complex.exp (Complex.log w * 2⁻¹)) w :=
    ((Complex.contDiffAt_log hw).mul contDiffAt_const).cexp
  refine (h1.restrict_scalars ℝ).congr_of_eventuallyEq ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hw] with w' hw'
  exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw') _

/-- The coordinate `endHomeo` at the added point is a diffeomorphism from the punctured disc onto
the end of the affine curve. -/
theorem end_smooth :
    (∀ z ∈ punctured, ContDiffAt ℝ ∞ endMap z) ∧ ∀ y ∈ curveEnd, ContDiffAt ℝ ∞ endInv y := by
  constructor
  · intro z hz
    have hid : ContDiffAt ℝ ∞ (fun z : ℂ => z) z := contDiffAt_id
    have hs : 1 - z ^ 6 ∈ Complex.slitPlane := mem_slitPlane_one_sub
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz.2 (by norm_num))
    have hr : ContDiffAt ℝ ∞ (fun z : ℂ => root (1 - z ^ 6)) z :=
      ContDiffAt.comp (g := root) z (contDiffAt_root hs) (contDiffAt_const.sub (hid.pow 6))
    exact ((contDiffAt_const.mul ((hid.inv hz.1).pow 3)).mul hr).prodMk ((hid.inv hz.1).pow 2)
  · intro y hy
    obtain ⟨h1, h2⟩ := curveEnd_ne_zero hy
    have hu : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => y.1) y := contDiffAt_fst
    have hv : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => y.2) y := contDiffAt_snd
    have hs : 1 - y.2⁻¹ ^ 3 ∈ Complex.slitPlane := mem_slitPlane_one_sub (by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hy.2) (by norm_num))
    have hr : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => root (1 - y.2⁻¹ ^ 3)) y :=
      ContDiffAt.comp (g := root) y (contDiffAt_root hs)
        (contDiffAt_const.sub ((hv.inv h2).pow 3))
    have h3 : endInv = fun y : ℂ × ℂ => I * y.2 * root (1 - y.2⁻¹ ^ 3) * y.1⁻¹ := by
      funext y; exact div_eq_mul_inv _ _
    rw [h3]
    exact ((contDiffAt_const.mul hv).mul hr).mul (hu.inv h1)

/-- The positive solution `a` of `a⁶ |1 - w| + a⁴ = 1`. -/
def endFactor (w : ℂ) : ℝ := scale (root (1 - w), 1)

theorem endFactor_spec (w : ℂ) :
    0 < endFactor w ∧ endFactor w ^ 6 * ‖1 - w‖ + endFactor w ^ 4 = 1 := by
  have h0 : ((root (1 - w), 1) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  obtain ⟨h1, h2⟩ := scale_spec h0
  refine ⟨h1, ?_⟩
  unfold sqNorm at h2
  simp only [← norm_pow, root_sq, one_pow, norm_one, mul_one] at h2
  exact h2

/-- `a` is a smooth function of `w = z⁶` for `|w| < 1`. -/
theorem contDiffAt_endFactor {w : ℂ} (hw : ‖w‖ < 1) : ContDiffAt ℝ ∞ endFactor w := by
  have h0 : ((root (1 - w), 1) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => root (1 - w)) w :=
    ContDiffAt.comp (g := root) w (contDiffAt_root (mem_slitPlane_one_sub hw))
      (contDiffAt_const.sub contDiffAt_id)
  exact ContDiffAt.comp (g := scale) w (contDiffAt_scale h0) (h1.prodMk contDiffAt_const)

/-- The scaling that moves the point with the coordinate `z` into the sphere has the factor
`|z| a(z⁶)`. -/
theorem scale_endMap {z : ℂ} (hz : z ∈ punctured) :
    scale (endMap z) = ‖z‖ * endFactor (z ^ 6) := by
  obtain ⟨h1, h2⟩ := endFactor_spec (z ^ 6)
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
  refine scale_eq (ne_zero_of_poly (by rw [(endMap_mem hz).1]; exact one_ne_zero))
    (mul_pos h0 h1) ?_
  have h3 : ‖root (1 - z ^ 6)‖ ^ 2 = ‖1 - z ^ 6‖ := by rw [← norm_pow, root_sq]
  unfold sqNorm endMap
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_I, one_mul, mul_pow, h3]
  rw [← h2]
  field_simp

/-- The coordinate `ζ₁ = z a(z⁶)`. -/
def endCoord (z : ℂ) : ℂ := z * endFactor (z ^ 6)

/-- On the fibre `f = |ζ₁|⁶`. -/
theorem poly_endCoord {z : ℂ} (hz : z ∈ punctured) :
    poly ((radialHomeo univ).symm (endIncl ⟨z, hz⟩) : ℂ × ℂ) = ((‖endCoord z‖ ^ 6 : ℝ) : ℂ) := by
  rw [poly_radialHomeo_symm]
  change ((scale (endMap z) ^ 6 : ℝ) : ℂ) = _
  rw [scale_endMap hz]
  unfold endCoord
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (endFactor_spec _).1.le]

/-- The coordinate `ζ₁` commutes with the rotations of order six. -/
theorem endCoord_rotate {w : ℂ} (hw : w ^ 6 = 1) (z : ℂ) : endCoord (w * z) = w * endCoord z := by
  unfold endCoord
  rw [mul_pow, hw, one_mul, mul_assoc]

theorem contDiffAt_endCoord {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ endCoord z := by
  have hid : ContDiffAt ℝ ∞ (fun z : ℂ => z) z := contDiffAt_id
  have h1 : ‖z ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by norm_num)
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => endFactor (z ^ 6)) z :=
    ContDiffAt.comp (g := endFactor) z (contDiffAt_endFactor h1) (hid.pow 6)
  exact hid.mul (ContDiffAt.comp (g := Complex.ofRealCLM) z
    Complex.ofRealCLM.contDiff.contDiffAt h2)

/-- `ζ₁ = a(0) z + O(|z|⁷)`. -/
theorem endCoord_isBigO :
    (fun z => endCoord z - endFactor 0 * z) =O[𝓝 0] fun z : ℂ => ‖z‖ ^ 7 := by
  have h1 : (fun w => endFactor w - endFactor 0) =O[𝓝 0] fun w : ℂ => w - 0 :=
    ((contDiffAt_endFactor (w := 0) (by simp)).differentiableAt (by simp)).isBigO_sub
  have h2 : Tendsto (fun z : ℂ => z ^ 6) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun z : ℂ => z ^ 6 := by fun_prop
    simpa using h.tendsto 0
  have h3 := (h1.comp_tendsto h2).norm_right
  have h4 := (Asymptotics.isBigO_refl (fun z : ℂ => ‖z‖) (𝓝 0)).mul h3.norm_left
  refine Asymptotics.IsBigO.of_norm_left ((h4.congr (fun z => ?_) fun z => ?_))
  · change ‖z‖ * ‖endFactor (z ^ 6) - endFactor 0‖ = ‖endCoord z - endFactor 0 * z‖
    unfold endCoord
    rw [show z * (endFactor (z ^ 6) : ℂ) - endFactor 0 * z =
      z * ((endFactor (z ^ 6) - endFactor 0 : ℝ) : ℂ) by push_cast; ring, norm_mul,
      Complex.norm_real]
  · change ‖z‖ * ‖z ^ 6 - 0‖ = ‖z‖ ^ 7
    rw [sub_zero, norm_pow]; ring

end Trefoil
end Elastic
