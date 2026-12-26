-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.SphereCoords
public import Elastic.Dent

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ContDiff

namespace Elastic
namespace Stereo
open Trefoil SphereCoords

/-! ### Stereographic projection of the unit sphere of `ℂ²`

The centre is `(0,i)`. The circle `{v = 0}` of the sphere corresponds to the unit circle in
the horizontal plane of `ℝ³`. -/

/-- The centre of the projection. -/
def pole : Pair := (0, Complex.I)

/-- `(u,v) ↦ (Re u, Im u, Re v) / (1 - Im v)`. -/
def proj3 (x : Pair) : Space 3 :=
  !₂[x.1.re / (1 - x.2.im), x.1.im / (1 - x.2.im), x.2.re / (1 - x.2.im)]

/-- The square of the Euclidean norm in coordinates. -/
def radSq (z : Space 3) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

/-- The inverse map: `u = 2(z₀ + i z₁)/(|z|² + 1)` and `v = (2 z₂ + i(|z|² - 1))/(|z|² + 1)`. -/
def lift3 (z : Space 3) : Pair :=
  (⟨2 * z 0 / (radSq z + 1), 2 * z 1 / (radSq z + 1)⟩,
    ⟨2 * z 2 / (radSq z + 1), (radSq z - 1) / (radSq z + 1)⟩)

variable {x : Pair} {z : Space 3} {t r : ℝ}

@[simp] theorem proj3_zero (x : Pair) : proj3 x 0 = x.1.re / (1 - x.2.im) := rfl
@[simp] theorem proj3_one (x : Pair) : proj3 x 1 = x.1.im / (1 - x.2.im) := rfl
@[simp] theorem proj3_two (x : Pair) : proj3 x 2 = x.2.re / (1 - x.2.im) := rfl

theorem radSq_nonneg (z : Space 3) : 0 ≤ radSq z := by unfold radSq; positivity

theorem radSq_pos (z : Space 3) : 0 < radSq z + 1 := by linarith [radSq_nonneg z]

theorem radSq_eq_norm (z : Space 3) : radSq z = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [radSq, sq_abs]

theorem sphere_iff :
    x ∈ threeSphere ↔ x.1.re ^ 2 + x.1.im ^ 2 + x.2.re ^ 2 + x.2.im ^ 2 = 1 := by
  change ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 ↔ _
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  constructor <;> intro h <;> linarith

theorem pole_mem : pole ∈ threeSphere := by simp [sphere_iff, pole]

/-- On the sphere the centre is the only point with `Im v = 1`. -/
theorem im_lt_one (hx : x ∈ threeSphere) (hp : x ≠ pole) : x.2.im < 1 := by
  rw [sphere_iff] at hx
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re])
    fun h => hp ?_
  rw [h] at hx
  have h1 : x.1.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re]
  have h2 : x.1.im = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re]
  have h3 : x.2.re = 0 := by nlinarith [sq_nonneg x.1.re, sq_nonneg x.1.im, sq_nonneg x.2.re]
  exact Prod.ext (Complex.ext h1 h2) (Complex.ext (by simpa [pole] using h3)
    (by simpa [pole] using h))

/-! ### The two maps are inverse to each other -/

theorem lift3_mem (z : Space 3) : lift3 z ∈ threeSphere := by
  have h := (radSq_pos z).ne'
  rw [sphere_iff]
  simp only [lift3]
  field_simp
  unfold radSq
  ring

theorem one_sub_im_lift3 (z : Space 3) : 1 - (lift3 z).2.im = 2 / (radSq z + 1) := by
  have h := (radSq_pos z).ne'
  simp only [lift3]
  field_simp
  ring

theorem lift3_ne_pole (z : Space 3) : lift3 z ≠ pole := by
  intro h
  have h1 := one_sub_im_lift3 z
  rw [h] at h1
  have h2 : 0 < 2 / (radSq z + 1) := div_pos two_pos (radSq_pos z)
  rw [← h1] at h2
  simp [pole] at h2

theorem proj3_lift3 (z : Space 3) : proj3 (lift3 z) = z := by
  have h := (radSq_pos z).ne'
  ext i
  fin_cases i
  · change (lift3 z).1.re / (1 - (lift3 z).2.im) = z 0
    rw [one_sub_im_lift3]
    simp only [lift3]
    field_simp
  · change (lift3 z).1.im / (1 - (lift3 z).2.im) = z 1
    rw [one_sub_im_lift3]
    simp only [lift3]
    field_simp
  · change (lift3 z).2.re / (1 - (lift3 z).2.im) = z 2
    rw [one_sub_im_lift3]
    simp only [lift3]
    field_simp

theorem radSq_proj3 (hx : x ∈ threeSphere) (hp : x ≠ pole) :
    radSq (proj3 x) + 1 = 2 / (1 - x.2.im) := by
  have h : 1 - x.2.im ≠ 0 := (sub_pos.mpr (im_lt_one hx hp)).ne'
  rw [sphere_iff] at hx
  simp only [radSq, proj3_zero, proj3_one, proj3_two]
  field_simp
  linear_combination hx

theorem lift3_proj3 (hx : x ∈ threeSphere) (hp : x ≠ pole) : lift3 (proj3 x) = x := by
  have h : 1 - x.2.im ≠ 0 := (sub_pos.mpr (im_lt_one hx hp)).ne'
  have hs := radSq_proj3 hx hp
  have hs' : radSq (proj3 x) - 1 = 2 / (1 - x.2.im) - 2 := by linarith
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simp only [lift3, hs, proj3_zero]
    field_simp
  · simp only [lift3, hs, proj3_one]
    field_simp
  · simp only [lift3, hs, proj3_two]
    field_simp
  · simp only [lift3, hs, hs']
    field_simp
    ring

theorem mapsTo_proj3 : MapsTo proj3 (threeSphere \ {pole}) univ := mapsTo_univ _ _

theorem mapsTo_lift3 : MapsTo lift3 univ (threeSphere \ {pole}) :=
  fun z _ => ⟨lift3_mem z, lift3_ne_pole z⟩

theorem leftInvOn_lift3 : LeftInvOn lift3 proj3 (threeSphere \ {pole}) :=
  fun _ hx => lift3_proj3 hx.1 hx.2

theorem rightInverse_lift3 : Function.RightInverse lift3 proj3 := proj3_lift3

theorem invOn_lift3 : InvOn lift3 proj3 (threeSphere \ {pole}) univ :=
  ⟨leftInvOn_lift3, fun z _ => proj3_lift3 z⟩

theorem bijOn_proj3 : BijOn proj3 (threeSphere \ {pole}) univ :=
  invOn_lift3.bijOn mapsTo_proj3 mapsTo_lift3

theorem bijOn_lift3 : BijOn lift3 univ (threeSphere \ {pole}) :=
  invOn_lift3.symm.bijOn mapsTo_lift3 mapsTo_proj3

theorem range_lift3 : range lift3 = threeSphere \ {pole} := by
  rw [← image_univ]
  exact bijOn_lift3.image_eq

/-! ### Smoothness -/

theorem contDiffAt_proj3_of_im (h : x.2.im ≠ 1) : ContDiffAt ℝ ∞ proj3 x := by
  have hn : 1 - x.2.im ≠ 0 := sub_ne_zero.mpr h.symm
  have hd : ContDiffAt ℝ ∞ (fun y : Pair => 1 - y.2.im) x :=
    contDiffAt_const.sub (Complex.imCLM.contDiff.contDiffAt.comp x contDiffAt_snd)
  refine contDiffAt_euclidean.mpr fun i => ?_
  fin_cases i
  · exact (Complex.reCLM.contDiff.contDiffAt.comp x contDiffAt_fst).div hd hn
  · exact (Complex.imCLM.contDiff.contDiffAt.comp x contDiffAt_fst).div hd hn
  · exact (Complex.reCLM.contDiff.contDiffAt.comp x contDiffAt_snd).div hd hn

theorem contDiffAt_proj3 (hx : x ∈ threeSphere) (hp : x ≠ pole) : ContDiffAt ℝ ∞ proj3 x :=
  contDiffAt_proj3_of_im (im_lt_one hx hp).ne

theorem contDiff_radSq : ContDiff ℝ ∞ radSq := by
  unfold radSq
  fun_prop

theorem contDiff_mk {a b : Space 3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun z => (⟨a z, b z⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)

theorem contDiff_lift3 : ContDiff ℝ ∞ lift3 := by
  have hs : ContDiff ℝ ∞ fun z => radSq z + 1 := contDiff_radSq.add contDiff_const
  have hn : ∀ z, radSq z + 1 ≠ 0 := fun z => (radSq_pos z).ne'
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Space 3 => 2 * z i / (radSq z + 1) := fun i =>
    ContDiff.div (by fun_prop) hs hn
  exact (contDiff_mk (hc 0) (hc 1)).prodMk
    (contDiff_mk (hc 2) ((contDiff_radSq.sub contDiff_const).div hs hn))

/-! ### The coordinates of the tube about `{v = 0}` -/

theorem cyl_sq (hz : cyl 0 z = (t,r)) : 0 ≤ r ∧ z 2 = t ∧ z 0 ^ 2 + z 1 ^ 2 = r ^ 2 := by
  rw [cyl_zero] at hz
  have h1 : z 2 = t := congrArg Prod.fst hz
  have h2 : √(z 0 ^ 2 + z 1 ^ 2) = r := congrArg Prod.snd hz
  refine ⟨h2 ▸ Real.sqrt_nonneg _, h1, ?_⟩
  rw [← h2, Real.sq_sqrt (by positivity)]

theorem radSq_cyl (hz : cyl 0 z = (t,r)) : radSq z = r ^ 2 + t ^ 2 := by
  obtain ⟨-, h1, h2⟩ := cyl_sq hz
  rw [radSq, h1, h2]

theorem norm_fst_lift3 (hz : cyl 0 z = (t,r)) :
    ‖(lift3 z).1‖ = 2 * r / (r ^ 2 + t ^ 2 + 1) := by
  obtain ⟨h0, -, h2⟩ := cyl_sq hz
  have hp : 0 < r ^ 2 + t ^ 2 + 1 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  simp only [lift3, radSq_cyl hz]
  field_simp
  linear_combination h2

theorem norm_snd_lift3 (hz : cyl 0 z = (t,r)) :
    ‖(lift3 z).2‖ = √(4 * t ^ 2 + (r ^ 2 + t ^ 2 - 1) ^ 2) / (r ^ 2 + t ^ 2 + 1) := by
  obtain ⟨-, h1, -⟩ := cyl_sq hz
  have hp : 0 < r ^ 2 + t ^ 2 + 1 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply,
    div_pow, Real.sq_sqrt (by positivity)]
  simp only [lift3, radSq_cyl hz, h1]
  field_simp
  ring

/-- The ratio `|v|/|u|` at height t and positive radius r. At r = 0 both
expressions use Lean's convention for division by zero. -/
theorem ratio_lift3 (hz : cyl 0 z = (t,r)) :
    ratio (lift3 z) = √(4 * t ^ 2 + (r ^ 2 + t ^ 2 - 1) ^ 2) / (2 * r) := by
  have hp : r ^ 2 + t ^ 2 + 1 ≠ 0 := by positivity
  rw [ratio, norm_fst_lift3 hz, norm_snd_lift3 hz, div_div_div_cancel_right₀ hp]

/-- The first component vanishes exactly on the vertical axis. -/
theorem fst_lift3_eq_zero (hz : cyl 0 z = (t,r)) : (lift3 z).1 = 0 ↔ r = 0 := by
  have hp : r ^ 2 + t ^ 2 + 1 ≠ 0 := by positivity
  rw [← norm_eq_zero, norm_fst_lift3 hz, div_eq_zero_iff]
  simp [hp]

theorem tube_bounds (hz : z ∈ tubeRegion) (hc : cyl 0 z = (t,r)) :
    3/4 ≤ r ∧ t ^ 2 + (r - 1) ^ 2 ≤ 1/16 := by
  have h : infDist z coreCircle ≤ 1/4 := hz
  rw [infDist_coreCircle hc, Real.sqrt_le_iff] at h
  have h2 : t ^ 2 + (r - 1) ^ 2 ≤ 1/16 := by linarith [h.2]
  exact ⟨by nlinarith [sq_nonneg t], h2⟩

/-- On the closed tube of radius `1/4` about the unit circle the first component is not zero. -/
theorem fst_lift3_ne_zero (hz : z ∈ tubeRegion) : (lift3 z).1 ≠ 0 := by
  have hc : cyl 0 z = ((cyl 0 z).1,(cyl 0 z).2) := rfl
  rw [Ne, fst_lift3_eq_zero hc]
  linarith [(tube_bounds hz hc).1]

/-- With `d² = t² + (r-1)²` we have `4t² + (r²+t²-1)² = d²(4r + d²)`, which is at most `r²`
for `d ≤ 1/4`. -/
theorem ratio_lift3_le (hz : z ∈ tubeRegion) : ratio (lift3 z) ≤ 1/2 := by
  obtain ⟨t, r, hc⟩ : ∃ t r, cyl 0 z = (t,r) := ⟨_, _, rfl⟩
  obtain ⟨hr, hd⟩ := tube_bounds hz hc
  have h0 : 0 < r := by linarith
  rw [ratio_lift3 hc, div_le_iff₀ (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have he : 4 * t ^ 2 + (r ^ 2 + t ^ 2 - 1) ^ 2 =
      (t ^ 2 + (r - 1) ^ 2) * (4 * r + (t ^ 2 + (r - 1) ^ 2)) := by ring
  have hm : (t ^ 2 + (r - 1) ^ 2) * (4 * r + (t ^ 2 + (r - 1) ^ 2)) ≤
      1/16 * (4 * r + 1/16) :=
    mul_le_mul hd (by linarith) (by positivity) (by norm_num)
  rw [he]
  refine hm.trans ?_
  nlinarith

/-- The unit circle is exactly the set where the second component vanishes. -/
theorem snd_lift3_eq_zero : (lift3 z).2 = 0 ↔ z ∈ coreCircle := by
  have hs := (radSq_pos z).ne'
  constructor
  · intro h
    have h1 : 2 * z 2 / (radSq z + 1) = 0 := congrArg Complex.re h
    have h2 : (radSq z - 1) / (radSq z + 1) = 0 := congrArg Complex.im h
    have h3 : z 2 = 0 := by simpa [hs] using h1
    have h4 : radSq z - 1 = 0 := by simpa [hs] using h2
    have h5 : z 0 ^ 2 + z 1 ^ 2 = 1 := by
      rw [radSq, h3] at h4
      linarith
    change cyl 0 z = (0,1)
    rw [cyl_zero, h3, h5, Real.sqrt_one]
  · intro h
    have hc : cyl 0 z = (0,1) := h
    have h1 : radSq z = 1 := by rw [radSq_cyl hc]; norm_num
    have h2 : z 2 = 0 := (cyl_sq hc).2.1
    exact Complex.ext (by simp [lift3, h2]) (by simp [lift3, h1])

theorem snd_lift3_of_core (hz : z ∈ coreCircle) : (lift3 z).2 = 0 := snd_lift3_eq_zero.mpr hz

/-- On the sphere without the centre the circle `{v = 0}` is mapped onto the unit circle. -/
theorem proj3_mem_core (hx : x ∈ threeSphere) (hp : x ≠ pole) :
    proj3 x ∈ coreCircle ↔ x.2 = 0 := by
  rw [← snd_lift3_eq_zero, lift3_proj3 hx hp]

/-! ### Horizontal circles -/

/-- The point of direction `a` on the horizontal circle of radius `r` at height `t`. -/
def circlePoint (t r : ℝ) (a : ℂ) : Space 3 := !₂[r * a.re, r * a.im, t]

theorem cyl_circlePoint (hr : 0 ≤ r) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    cyl 0 (circlePoint t r a) = (t,r) := by
  have h1 : a.re ^ 2 + a.im ^ 2 = 1 := by
    have h := Complex.sq_norm a
    rw [ha, Complex.normSq_apply] at h
    linarith
  have h2 : (r * a.re) ^ 2 + (r * a.im) ^ 2 = r ^ 2 := by linear_combination r ^ 2 * h1
  rw [cyl_zero]
  simp [circlePoint, h2, Real.sqrt_sq hr]

theorem fst_circlePoint (hr : 0 ≤ r) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    (lift3 (circlePoint t r a)).1 = ((2 * r / (r ^ 2 + t ^ 2 + 1) : ℝ) : ℂ) * a := by
  have hs := radSq_cyl (cyl_circlePoint hr t ha)
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]
    simp only [lift3, hs]
    change 2 * (r * a.re) / _ = _
    ring
  · rw [Complex.im_ofReal_mul]
    simp only [lift3, hs]
    change 2 * (r * a.im) / _ = _
    ring

theorem fst_circlePoint_ne (hr : 0 < r) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    (lift3 (circlePoint t r a)).1 ≠ 0 := by
  rw [Ne, fst_lift3_eq_zero (cyl_circlePoint hr.le t ha)]
  exact hr.ne'

theorem dir_circlePoint (hr : 0 < r) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    dir (lift3 (circlePoint t r a)).1 = a := by
  rw [fst_circlePoint hr.le t ha, dir_mul (by positivity), dir_of_unit ha]

/-- The normal coordinate does not depend on the direction. -/
theorem normal_circlePoint (hr : 0 < r) (t : ℝ) {a : ℂ} (ha : ‖a‖ = 1) :
    normal (lift3 (circlePoint t r a)) =
      (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I := by
  have hc := cyl_circlePoint hr.le t ha
  have hs := radSq_cyl hc
  have hp : r ^ 2 + t ^ 2 + 1 ≠ 0 := by positivity
  have he : (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I =
      ((t / r : ℝ) : ℂ) + (((r ^ 2 + t ^ 2 - 1) / (2 * r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, normal, norm_fst_lift3 hc]
  apply Complex.ext
  · rw [Complex.div_ofReal_re]
    simp only [lift3, hs, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
      mul_zero, add_zero]
    change 2 * t / _ / _ = _
    field_simp
  · rw [Complex.div_ofReal_im]
    simp only [lift3, hs, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im,
      mul_one, zero_add]
    field_simp

/-- For the parameters of the rectangle the imaginary part is negative. -/
theorem normal_im_neg (h : (t,r) ∈ closedBand) : (r ^ 2 + t ^ 2 - 1) / (2 * r) < 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  exact div_neg_of_neg_of_pos (by nlinarith) (by linarith)

theorem box_pos (h : (t,r) ∈ closedBand) : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/5) h.2.1

theorem normalValue_ne (h : (t,r) ∈ closedBand) :
    (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I ≠ 0 := by
  intro h0
  have he : (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I =
      ((t / r : ℝ) : ℂ) + (((r ^ 2 + t ^ 2 - 1) / (2 * r) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he] at h0
  have h1 := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add, Complex.zero_im] at h1
  exact (normal_im_neg h).ne h1

/-- The horizontal circles over the parameter rectangle, in the coordinates of the sphere. -/
theorem horizontal_circle (h : (t,r) ∈ closedBand) {a : ℂ} (ha : ‖a‖ = 1)
    (hz : z = !₂[r * a.re, r * a.im, t]) :
    dir (lift3 z).1 = a ∧
      normal (lift3 z) = (t:ℂ) / r + (((r:ℂ) ^ 2 + (t:ℂ) ^ 2 - 1) / (2 * r)) * Complex.I ∧
      normal (lift3 z) ≠ 0 := by
  have hr := box_pos h
  have hz' : z = circlePoint t r a := hz
  subst hz'
  have hn := normal_circlePoint hr t ha
  exact ⟨dir_circlePoint hr t ha, hn, hn ▸ normalValue_ne h⟩

end Stereo
end Elastic
