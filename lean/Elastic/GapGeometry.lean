-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Polar

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The arc of angles of modulus at most `e` on the horizontal circle of radius `r`
around the vertical axis, at height `t`. -/
def targetArc (t r e : ℝ) : Set (Space 3) :=
  {x | cyl 0 x = (t,r) ∧ |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| ≤ e}

/-- The point of angle `θ` on the horizontal circle of radius `r` at height `t`. -/
def arcPoint (t r θ : ℝ) : Space 3 := !₂[r * Real.cos θ, r * Real.sin θ, t]

def positiveEndpoint (t r e : ℝ) : Space 3 := !₂[r * Real.cos e, r * Real.sin e, t]

def negativeEndpoint (t r e : ℝ) : Space 3 := !₂[r * Real.cos e, -(r * Real.sin e), t]

/-- The unit circle in the horizontal plane through the origin. -/
def coreCircle : Set (Space 3) := {x | cyl 0 x = (0,1)}

variable {t r e : ℝ}

theorem arcPoint_pos (t r e : ℝ) : arcPoint t r e = positiveEndpoint t r e := rfl

theorem arcPoint_neg (t r e : ℝ) : arcPoint t r (-e) = negativeEndpoint t r e := by
  simp [arcPoint, negativeEndpoint]

theorem continuous_arcPoint (t r : ℝ) : Continuous (arcPoint t r) := by
  unfold arcPoint
  fun_prop

theorem cyl_zero (x : Space 3) : cyl 0 x = (x 2, √(x 0 ^ 2 + x 1 ^ 2)) := by
  simp [cyl, proj, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem cyl_arcPoint (hr : 0 ≤ r) (t θ : ℝ) : cyl 0 (arcPoint t r θ) = (t,r) := by
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [cyl_zero]
  simp [arcPoint, h, Real.sqrt_sq hr]

theorem arg_arcPoint (hr : 0 < r) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg ((arcPoint t r θ 0 : ℂ) + (arcPoint t r θ 1 : ℂ) * Complex.I) = θ := by
  have h : (arcPoint t r θ 0 : ℂ) + (arcPoint t r θ 1 : ℂ) * Complex.I =
      r * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    simp [arcPoint]
    ring
  rw [h, Complex.arg_mul_cos_add_sin_mul_I hr hθ]

/-- A point is determined by its height, its distance from the axis and its angle. -/
theorem eq_arcPoint {x : Space 3} (hx : cyl 0 x = (t,r)) :
    x = arcPoint t r (Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) := by
  set w : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I with hw
  have h0 : w.re = x 0 := by simp [hw]
  have h1 : w.im = x 1 := by simp [hw]
  have hn : ‖w‖ = r := by
    have h := congrArg Prod.snd hx
    rw [cyl_zero] at h
    rw [Complex.norm_def, Complex.normSq_apply, h0, h1, ← pow_two, ← pow_two]
    exact h
  have h2 : x 2 = t := congrArg Prod.fst hx
  have hc : r * Real.cos (Complex.arg w) = x 0 := by
    rw [← hn, Complex.norm_mul_cos_arg, h0]
  have hs : r * Real.sin (Complex.arg w) = x 1 := by
    rw [← hn, Complex.norm_mul_sin_arg, h1]
  ext i
  fin_cases i
  · simp [arcPoint, hc]
  · simp [arcPoint, hs]
  · simp [arcPoint, h2]

theorem targetArc_eq_image (hr : 0 < r) (he : e < Real.pi) (t : ℝ) :
    targetArc t r e = arcPoint t r '' Icc (-e) e := by
  ext x
  constructor
  · rintro ⟨hx, ha⟩
    exact ⟨_, abs_le.mp ha, (eq_arcPoint hx).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨cyl_arcPoint hr.le t θ, ?_⟩
    rw [arg_arcPoint hr t ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
    exact abs_le.mpr hθ

theorem lt_pi_of_lt_one (he : e < 1) : e < Real.pi := by
  linarith [Real.pi_gt_three]

theorem isCompact_targetArc (hr : 0 < r) (he : e < 1) (t : ℝ) :
    IsCompact (targetArc t r e) := by
  rw [targetArc_eq_image hr (lt_pi_of_lt_one he)]
  exact isCompact_Icc.image (continuous_arcPoint t r)

theorem isConnected_targetArc (hr : 0 < r) (he0 : 0 ≤ e) (he : e < 1) (t : ℝ) :
    IsConnected (targetArc t r e) := by
  rw [targetArc_eq_image hr (lt_pi_of_lt_one he)]
  exact (isConnected_Icc (by linarith)).image _ (continuous_arcPoint t r).continuousOn

/-- A chord is at most as long as the arc. -/
theorem dist_arcPoint_le (hr : 0 ≤ r) (t a b : ℝ) :
    dist (arcPoint t r a) (arcPoint t r b) ≤ r * |a - b| := by
  have h : (r * Real.cos a - r * Real.cos b) ^ 2 + (r * Real.sin a - r * Real.sin b) ^ 2 ≤
      (r * |a - b|) ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := a - b)
    rw [Real.cos_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
    rw [mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simpa [Fin.sum_univ_three, arcPoint, Real.dist_eq, sq_abs] using h

theorem dist_le_of_mem_targetArc (hr : 0 < r) (hr1 : r ≤ 1) (he : e < 1)
    {x y : Space 3} (hx : x ∈ targetArc t r e) (hy : y ∈ targetArc t r e) :
    dist x y ≤ 2 * e := by
  rw [targetArc_eq_image hr (lt_pi_of_lt_one he)] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  have hab : |a - b| ≤ 2 * e :=
    abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  calc dist (arcPoint t r a) (arcPoint t r b) ≤ r * |a - b| := dist_arcPoint_le hr.le t a b
    _ ≤ 1 * |a - b| := mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
    _ ≤ 2 * e := by rwa [one_mul]

theorem diam_targetArc_le (hr : 0 < r) (hr1 : r ≤ 1) (he0 : 0 ≤ e) (he : e < 1) (t : ℝ) :
    diam (targetArc t r e) ≤ 2 * e :=
  diam_le_of_forall_dist_le (by linarith) fun _ hx _ hy =>
    dist_le_of_mem_targetArc hr hr1 he hx hy

theorem ediam_targetArc_le (hr : 0 < r) (hr1 : r ≤ 1) (he : e < 1) (t : ℝ) :
    ediam (targetArc t r e) ≤ ENNReal.ofReal (2 * e) :=
  ediam_le_of_forall_dist_le fun _ hx _ hy => dist_le_of_mem_targetArc hr hr1 he hx hy

/-- The points of angle exactly `e` in modulus are the positive and negative endpoints,
which coincide for `e = 0`. -/
theorem targetArc_ends (hr : 0 < r) (he0 : 0 ≤ e) (he : e < 1) (t : ℝ) :
    {x ∈ targetArc t r e | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| = e} =
      {positiveEndpoint t r e, negativeEndpoint t r e} := by
  have hpi := lt_pi_of_lt_one he
  have hp := arg_arcPoint hr t (θ := e) ⟨by linarith, hpi.le⟩
  have hm := arg_arcPoint hr t (θ := -e) ⟨by linarith, by linarith⟩
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, ha⟩
    have h := eq_arcPoint hx.1
    rcases (abs_eq he0).mp ha with h1 | h1
    · left; rw [h, h1, arcPoint_pos]
    · right; rw [h, h1, arcPoint_neg]
  · rintro (rfl | rfl)
    · rw [← arcPoint_pos]
      have ha : |Complex.arg ((arcPoint t r e 0 : ℂ) +
          (arcPoint t r e 1 : ℂ) * Complex.I)| = e := by
        rw [hp, abs_of_nonneg he0]
      exact ⟨⟨cyl_arcPoint hr.le t e, ha.le⟩, ha⟩
    · rw [← arcPoint_neg]
      have ha : |Complex.arg ((arcPoint t r (-e) 0 : ℂ) +
          (arcPoint t r (-e) 1 : ℂ) * Complex.I)| = e := by
        rw [hm, abs_neg, abs_of_nonneg he0]
      exact ⟨⟨cyl_arcPoint hr.le t (-e), ha.le⟩, ha⟩

theorem positiveEndpoint_mem (hr : 0 < r) (he0 : 0 ≤ e) (he : e < 1) (t : ℝ) :
    positiveEndpoint t r e ∈ targetArc t r e := by
  have h : positiveEndpoint t r e ∈
      ({positiveEndpoint t r e, negativeEndpoint t r e} : Set (Space 3)) := by simp
  rw [← targetArc_ends hr he0 he t] at h
  exact h.1

theorem negativeEndpoint_mem (hr : 0 < r) (he0 : 0 ≤ e) (he : e < 1) (t : ℝ) :
    negativeEndpoint t r e ∈ targetArc t r e := by
  have h : negativeEndpoint t r e ∈
      ({positiveEndpoint t r e, negativeEndpoint t r e} : Set (Space 3)) := by simp
  rw [← targetArc_ends hr he0 he t] at h
  exact h.1

theorem endpoints_ne (hr : 0 < r) (he0 : 0 < e) (he : e < 1) (t : ℝ) :
    positiveEndpoint t r e ≠ negativeEndpoint t r e := by
  intro h
  have h1 : r * Real.sin e = -(r * Real.sin e) := by
    simpa [positiveEndpoint, negativeEndpoint] using congrArg (fun x : Space 3 => x 1) h
  have := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi he0 (lt_pi_of_lt_one he))
  linarith

/-- Every point of the arc is within `2 e` of its positive endpoint. -/
theorem dist_positiveEndpoint_le (hr : 0 < r) (hr1 : r ≤ 1) (he0 : 0 ≤ e) (he : e < 1)
    {x : Space 3} (hx : x ∈ targetArc t r e) : dist x (positiveEndpoint t r e) ≤ 2 * e :=
  dist_le_of_mem_targetArc hr hr1 he hx (positiveEndpoint_mem hr he0 he t)

/-- The arc for the parameters used over the gap and for the missing piece of the
unit circle. -/
theorem targetArc_geometry (he0 : 0 < e) (he : e < 1) (hr : 0 < r) (hr1 : r ≤ 1) (t : ℝ) :
    IsCompact (targetArc t r e) ∧ IsConnected (targetArc t r e) ∧
      diam (targetArc t r e) ≤ 2 * e ∧
      {x ∈ targetArc t r e | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| = e} =
        {positiveEndpoint t r e, negativeEndpoint t r e} ∧
      positiveEndpoint t r e ∈ targetArc t r e :=
  ⟨isCompact_targetArc hr he t, isConnected_targetArc hr he0.le he t,
    diam_targetArc_le hr hr1 he0.le he t, targetArc_ends hr he0.le he t,
    positiveEndpoint_mem hr he0.le he t⟩

/-- The part of the unit circle over the gap. -/
theorem targetArc_core (e : ℝ) : targetArc 0 1 e =
    coreCircle ∩ {x | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| ≤ e} := rfl

/-- Each point of the unit circle over the gap is within `2 e` of a point of the unit
circle whose angle has modulus at least `e`. -/
theorem core_near_kept (he0 : 0 ≤ e) (he : e < 1) {x : Space 3} (hx : x ∈ coreCircle) :
    ∃ y ∈ coreCircle, e ≤ |Complex.arg ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)| ∧
      dist x y ≤ 2 * e := by
  rcases le_total e |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| with h | h
  · exact ⟨x, hx, h, by rw [dist_self]; linarith⟩
  · have hp := positiveEndpoint_mem one_pos he0 he 0
    refine ⟨_, hp.1, ?_, dist_positiveEndpoint_le one_pos le_rfl he0 he ⟨hx, h⟩⟩
    have ha := arg_arcPoint one_pos 0 (θ := e)
      ⟨by linarith [Real.pi_pos], (lt_pi_of_lt_one he).le⟩
    rw [← arcPoint_pos, ha]
    exact le_abs_self e

/-! ### The distance from the unit circle -/

theorem isCompact_coreCircle : IsCompact coreCircle := by
  have h : coreCircle = arcPoint 0 1 '' Icc (-Real.pi) Real.pi := by
    ext x
    constructor
    · intro hx
      exact ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, (eq_arcPoint hx).symm⟩
    · rintro ⟨θ, -, rfl⟩
      exact cyl_arcPoint zero_le_one 0 θ
  rw [h]
  exact isCompact_Icc.image (continuous_arcPoint 0 1)

theorem coreCircle_nonempty : coreCircle.Nonempty :=
  ⟨arcPoint 0 1 0, cyl_arcPoint zero_le_one 0 0⟩

/-- The distance of two points is at least the distance of their positions in the
half-plane of heights and radii. -/
theorem sqrt_le_dist {x y : Space 3} {a b : ℝ} (hx : cyl 0 x = (t,r)) (hy : cyl 0 y = (a,b)) :
    √((t - a) ^ 2 + (r - b) ^ 2) ≤ dist x y := by
  have hxt : x 2 = t := congrArg Prod.fst hx
  have hyt : y 2 = a := congrArg Prod.fst hy
  have hxr : dist (proj x) 0 = r := congrArg Prod.snd hx
  have hyr : dist (proj y) 0 = b := congrArg Prod.snd hy
  rw [dist_zero_right] at hxr hyr
  have h : |r - b| ≤ dist (proj x) (proj y) := by
    rw [← hxr, ← hyr, dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  have h2 : (r - b) ^ 2 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)] at h3
    simpa [Fin.sum_univ_two, proj, Real.dist_eq, sq_abs] using h3
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs, hxt, hyt]
  linarith

theorem dist_arcPoint_same (t r θ : ℝ) :
    dist (arcPoint t r θ) (arcPoint 0 1 θ) = √(t ^ 2 + (r - 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp [arcPoint]
  linear_combination (r - 1) ^ 2 * Real.sin_sq_add_cos_sq θ

/-- The distance of a point from the unit circle in terms of its height and radius. -/
theorem infDist_coreCircle {x : Space 3} (hx : cyl 0 x = (t,r)) :
    infDist x coreCircle = √(t ^ 2 + (r - 1) ^ 2) := by
  apply le_antisymm
  · rw [← dist_arcPoint_same t r (Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)),
      ← eq_arcPoint hx]
    exact infDist_le_dist_of_mem (cyl_arcPoint zero_le_one 0 _)
  · refine (le_infDist coreCircle_nonempty).mpr fun y hy => ?_
    simpa using sqrt_le_dist hx hy

/-- The circles over the parameter rectangle have distance between `3/20` and `21/100`
from the unit circle. -/
theorem infDist_circle_mem {x : Space 3} (hx : cyl 0 x = (t,r)) (ht : |t| ≤ 1/16)
    (hr : r ∈ Icc (4/5 : ℝ) (17/20)) :
    infDist x coreCircle ∈ Icc (3/20 : ℝ) (21/100) := by
  have h1 := abs_le.mp ht
  have ht2 : t ^ 2 ≤ (1/16) ^ 2 := sq_le_sq' h1.1 h1.2
  rw [infDist_coreCircle hx]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith [hr.1, hr.2, sq_nonneg t]
  · refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    nlinarith [hr.1, hr.2]

theorem infDist_point_mem (v : Space 2) (hv : ‖v‖ = r) (ht : |t| ≤ 1/16)
    (hr : r ∈ Icc (4/5 : ℝ) (17/20)) :
    infDist (!₂[v 0, v 1, t] : Space 3) coreCircle ∈ Icc (3/20 : ℝ) (21/100) := by
  refine infDist_circle_mem (t := t) (r := r) ?_ ht hr
  have hp : proj (!₂[v 0, v 1, t] : Space 3) = v := by
    ext i
    fin_cases i <;> rfl
  rw [cyl, hp, dist_zero_right, hv]
  rfl

/-- Every point of the horizontal disc bounded by such a circle has distance at least
`3/20` from the unit circle. -/
theorem disc_far_from_core {x : Space 3} (hx : (cyl 0 x).2 ≤ 17/20) :
    3/20 ≤ infDist x coreCircle := by
  rw [infDist_coreCircle (t := (cyl 0 x).1) (r := (cyl 0 x).2) rfl]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (cyl 0 x).1]

end Elastic
