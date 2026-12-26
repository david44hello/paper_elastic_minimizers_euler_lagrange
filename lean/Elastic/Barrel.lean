-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Coordinates

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- A smooth cutoff, equal to one for `s ≤ 1/4` and to zero for `1/2 ≤ s`. -/
def barrelCutoff (s : ℝ) : ℝ := Real.smoothTransition (2 - 4 * s)

/-- The unit ball is stretched by the inverse square root of this function. It equals
`1 - s` for `s ≤ 1/4`, where the sphere becomes flat, and it is at least `1/2`. -/
def barrelProfile (s : ℝ) : ℝ := 1 - barrelCutoff s * s

theorem barrelCutoff_nonneg (s : ℝ) : 0 ≤ barrelCutoff s := Real.smoothTransition.nonneg _

theorem barrelCutoff_le_one (s : ℝ) : barrelCutoff s ≤ 1 := Real.smoothTransition.le_one _

theorem barrelCutoff_eq_one {s : ℝ} (hs : s ≤ 1 / 4) : barrelCutoff s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem barrelCutoff_eq_zero {s : ℝ} (hs : 1 / 2 ≤ s) : barrelCutoff s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem barrelProfile_eq {s : ℝ} (hs : s ≤ 1 / 4) : barrelProfile s = 1 - s := by
  rw [barrelProfile, barrelCutoff_eq_one hs, one_mul]

theorem half_le_barrelProfile (s : ℝ) : 1 / 2 ≤ barrelProfile s := by
  rw [barrelProfile]
  rcases le_total s (1 / 2) with hs | hs
  · nlinarith [mul_le_mul_of_nonneg_left hs (barrelCutoff_nonneg s), barrelCutoff_le_one s]
  · rw [barrelCutoff_eq_zero hs]
    norm_num

theorem barrelProfile_pos (s : ℝ) : 0 < barrelProfile s :=
  lt_of_lt_of_le (by norm_num) (half_le_barrelProfile s)

theorem one_sub_le_barrelProfile {s : ℝ} (hs : 0 ≤ s) : 1 - s ≤ barrelProfile s := by
  rw [barrelProfile]
  nlinarith [mul_le_mul_of_nonneg_right (barrelCutoff_le_one s) hs]

theorem contDiff_barrelProfile : ContDiff ℝ (⊤ : ℕ∞) barrelProfile := by
  have h : ContDiff ℝ (⊤ : ℕ∞) barrelCutoff :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact contDiff_const.sub (h.mul contDiff_id)

theorem contDiff_sqrt_barrelProfile : ContDiff ℝ (⊤ : ℕ∞) fun s => √(barrelProfile s) :=
  contDiff_barrelProfile.sqrt fun s => (barrelProfile_pos s).ne'

/-- The rounded cylinder of radius `B` and half-height `a`, parametrized by the ball. -/
def barrel (B a : ℝ) (x : Space 3) : ℝ × ℂ :=
  (a * x 0 / √(barrelProfile (x 1 ^ 2 + x 2 ^ 2)), (B : ℂ) * ((x 1 : ℂ) + (x 2 : ℂ) * Complex.I))

/-- The inverse of `barrel` for nonzero B and a. -/
def barrelInv (B a : ℝ) (z : ℝ × ℂ) : Space 3 :=
  !₂[z.1 * √(barrelProfile ((z.2.re / B) ^ 2 + (z.2.im / B) ^ 2)) / a, z.2.re / B, z.2.im / B]

variable {B a : ℝ}

theorem barrel_re (x : Space 3) : (barrel B a x).2.re = B * x 1 := by simp [barrel]

theorem barrel_im (x : Space 3) : (barrel B a x).2.im = B * x 2 := by simp [barrel]

theorem barrelInv_barrel (hB : B ≠ 0) (ha : a ≠ 0) (x : Space 3) :
    barrelInv B a (barrel B a x) = x := by
  have h1 : (barrel B a x).2.re / B = x 1 := by rw [barrel_re]; field_simp
  have h2 : (barrel B a x).2.im / B = x 2 := by rw [barrel_im]; field_simp
  have hq := (Real.sqrt_pos.2 (barrelProfile_pos (x 1 ^ 2 + x 2 ^ 2))).ne'
  rw [barrelInv, h1, h2]
  ext i
  fin_cases i
  · simp only [barrel]
    simp
    field_simp
  · simp
  · simp

theorem barrel_barrelInv (hB : B ≠ 0) (ha : a ≠ 0) (z : ℝ × ℂ) :
    barrel B a (barrelInv B a z) = z := by
  have hq := (Real.sqrt_pos.2
    (barrelProfile_pos ((z.2.re / B) ^ 2 + (z.2.im / B) ^ 2))).ne'
  have h0 : barrelInv B a z 0 =
    z.1 * √(barrelProfile ((z.2.re / B) ^ 2 + (z.2.im / B) ^ 2)) / a := by simp [barrelInv]
  have h1 : barrelInv B a z 1 = z.2.re / B := by simp [barrelInv]
  have h2 : barrelInv B a z 2 = z.2.im / B := by simp [barrelInv]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · rw [barrel, h0, h1, h2]
    generalize √(barrelProfile ((z.2.re / B) ^ 2 + (z.2.im / B) ^ 2)) = r at hq ⊢
    field_simp
  · rw [barrel_re, h1]
    field_simp
  · rw [barrel_im, h2]
    field_simp

theorem contDiff_barrel (B a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (barrel B a) := by
  have hx (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun x : Space 3 => x i :=
    (contDiff_euclidean.1 contDiff_id) i
  have hz (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun x : Space 3 => (x i : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hx i)
  refine ContDiff.prodMk ?_ (contDiff_const.mul ((hz 1).add ((hz 2).mul contDiff_const)))
  exact (contDiff_const.mul (hx 0)).div
    (contDiff_sqrt_barrelProfile.comp (((hx 1).pow 2).add ((hx 2).pow 2)))
    fun x => (Real.sqrt_pos.2 (barrelProfile_pos _)).ne'

theorem contDiff_barrelInv (B a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (barrelInv B a) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℂ => z.2.re / B :=
    (Complex.reCLM.contDiff.comp contDiff_snd).div_const B
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℂ => z.2.im / B :=
    (Complex.imCLM.contDiff.comp contDiff_snd).div_const B
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℝ × ℂ =>
      z.1 * √(barrelProfile ((z.2.re / B) ^ 2 + (z.2.im / B) ^ 2)) / a :=
    (contDiff_fst.mul (contDiff_sqrt_barrelProfile.comp ((h1.pow 2).add (h2.pow 2)))).div_const a
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [barrelInv] using h0
  · simpa [barrelInv] using h1
  · simpa [barrelInv] using h2

theorem coordinatesAt_barrel (hB : B ≠ 0) (ha : a ≠ 0) (x : Space 3) :
    CoordinatesAt (barrel B a) x :=
  ⟨(contDiff_barrel B a).contDiffAt, barrelInv B a, (contDiff_barrelInv B a).contDiffAt,
    Eventually.of_forall (barrelInv_barrel hB ha)⟩

theorem mem_barrel_image (hB : B ≠ 0) (ha : a ≠ 0) (S : Set (Space 3)) (z : ℝ × ℂ) :
    z ∈ barrel B a '' S ↔ barrelInv B a z ∈ S := by
  rw [Set.image_eq_preimage_of_inverse (barrelInv_barrel hB ha) (barrel_barrelInv hB ha)]
  rfl

theorem space_three_norm_sq (x : Space 3) : ‖x‖ ^ 2 = x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, add_assoc]

theorem abs_barrel_fst_le (ha : 0 < a) {x : Space 3} (hx : x ∈ closedBall (0 : Space 3) 1) :
    |(barrel B a x).1| ≤ a := by
  have hn : ‖x‖ ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.1 hx
    nlinarith [norm_nonneg x]
  rw [space_three_norm_sq] at hn
  have hs : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hq := Real.sqrt_pos.2 (barrelProfile_pos (x 1 ^ 2 + x 2 ^ 2))
  have h : |x 0| ≤ √(barrelProfile (x 1 ^ 2 + x 2 ^ 2)) :=
    Real.abs_le_sqrt (by linarith [one_sub_le_barrelProfile hs])
  rw [barrel, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hq, div_le_iff₀ hq]
  exact mul_le_mul_of_nonneg_left h ha.le

/-- Over the disc of radius `B/2` the squared norm of the inverse image is elementary. -/
theorem barrelInv_norm_sq (hB : 0 < B) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ B / 2) :
    ∃ s : ℝ, s ≤ 1 / 4 ∧ ‖barrelInv B a (t, w)‖ ^ 2 = (t / a) ^ 2 * (1 - s) + s := by
  have he : (w.re / B) ^ 2 + (w.im / B) ^ 2 = (‖w‖ / B) ^ 2 := by
    rw [div_pow, div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hs : (w.re / B) ^ 2 + (w.im / B) ^ 2 ≤ 1 / 4 := by
    have h : ‖w‖ / B ≤ 1 / 2 := by rw [div_le_iff₀ hB]; linarith
    have h0 : 0 ≤ ‖w‖ / B := by positivity
    rw [he]
    nlinarith
  refine ⟨_, hs, ?_⟩
  have h0 : barrelInv B a (t, w) 0 =
    t * √(barrelProfile ((w.re / B) ^ 2 + (w.im / B) ^ 2)) / a := by simp [barrelInv]
  have h1 : barrelInv B a (t, w) 1 = w.re / B := by simp [barrelInv]
  have h2 : barrelInv B a (t, w) 2 = w.im / B := by simp [barrelInv]
  rw [space_three_norm_sq, h0, h1, h2, mul_div_right_comm, mul_pow,
    Real.sq_sqrt (barrelProfile_pos _).le, barrelProfile_eq hs]

theorem barrel_mem_closedBall (hB : 0 < B) (ha : 0 < a) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ B / 2) :
    (t, w) ∈ barrel B a '' closedBall 0 1 ↔ |t| ≤ a := by
  obtain ⟨s, hs, hn⟩ := barrelInv_norm_sq (a := a) hB t hw
  have h : |t| ≤ a ↔ (t / a) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos ha, div_le_one ha]
  rw [mem_barrel_image hB.ne' ha.ne', mem_closedBall_zero_iff,
    ← sq_le_one_iff₀ (norm_nonneg _), hn, h]
  constructor <;> intro h' <;> nlinarith

theorem barrel_mem_ball (hB : 0 < B) (ha : 0 < a) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ B / 2) :
    (t, w) ∈ barrel B a '' ball 0 1 ↔ |t| < a := by
  obtain ⟨s, hs, hn⟩ := barrelInv_norm_sq (a := a) hB t hw
  have h : |t| < a ↔ (t / a) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos ha, div_lt_one ha]
  rw [mem_barrel_image hB.ne' ha.ne', mem_ball_zero_iff,
    ← sq_lt_one_iff₀ (norm_nonneg _), hn, h]
  constructor <;> intro h' <;> nlinarith

/-- A closed ball in `ℝ × ℂ` that agrees with the cylinder `|t| ≤ π - e` over the disc
of radius `B/2` and stays in the slab `|t| ≤ π - e` everywhere. -/
theorem exists_barrel {B e : ℝ} (hB : 4 < B) (_he : 0 < e) (he' : e < 1) :
    ∃ c : Space 3 → ℝ × ℂ, Function.Injective c ∧ (∀ x, CoordinatesAt c x) ∧
      (∀ x ∈ closedBall (0 : Space 3) 1, |(c x).1| ≤ Real.pi - e) ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ B / 2 →
        (((t, w) ∈ c '' closedBall 0 1 ↔ |t| ≤ Real.pi - e) ∧
          ((t, w) ∈ c '' ball 0 1 ↔ |t| < Real.pi - e)) := by
  have hB' : 0 < B := by linarith
  have ha : 0 < Real.pi - e := by linarith [Real.pi_gt_three]
  exact ⟨barrel B (Real.pi - e),
    Function.LeftInverse.injective (barrelInv_barrel hB'.ne' ha.ne'),
    coordinatesAt_barrel hB'.ne' ha.ne', fun x hx => abs_barrel_fst_le ha hx,
    fun t w hw => ⟨barrel_mem_closedBall hB' ha t hw, barrel_mem_ball hB' ha t hw⟩⟩

end Elastic
