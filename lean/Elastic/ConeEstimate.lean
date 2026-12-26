-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Cone
public import Elastic.Gluing

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius
namespace Elastic.Cone

theorem exists_average : ∃ φ : V → ℝ, test (ball 0 1) φ ∧ (∫ v, φ v) = 1 := by
  let f : ContDiffBump (0 : V) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  refine ⟨f.normed volume,⟨f.contDiff_normed,f.hasCompactSupport_normed,?_⟩,f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  exact closedBall_subset_ball (by norm_num [f])

variable {φ u : V → ℝ}

theorem avg_continuous (hφ : test (ball 0 1) φ) (hu : Continuous u) (x c : V) (r : ℝ) :
    ContinuousOn (avg φ u x c r) (Icc 0 1) := by
  refine continuousOn_integral_of_compact_support
    (f := fun t v => φ v * u (step x c r t v)) hφ.2.1 ?_ ?_
  · have hc := hφ.1.continuous
    simp only [step]
    fun_prop
  · intro t v _ hv
    rw [image_eq_zero_of_notMem_tsupport hv,zero_mul]

theorem avg_start (hφ : (∫ v, φ v) = 1) (x c : V) (r : ℝ) : avg φ u x c r 0 = u x := by
  simp [avg,step,integral_mul_const,hφ]

theorem avg_end (x y c : V) (r : ℝ) : avg φ u x c r 1 = avg φ u y c r 1 := by
  have h (a v : V) : step a c r 1 v = c + r • v := by rw [step,one_smul]; abel
  simp only [avg,h]

/-- Comparison with the primitive of the integrable power bound. The bound
can be singular at zero, where continuity suffices. -/
theorem increment {f g : ℝ → ℝ} {α B : ℝ} (hα : 0 < α) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≤ B * t ^ (α - 1)) :
    f 1 - f 0 ≤ B / α := by
  let F := fun t : ℝ => f t - (B / α) * t ^ α
  have hf (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) :
      HasDerivAt F (g t - B * t ^ (α - 1)) t := by
    rw [interior_Icc] at ht
    have hr := (Real.hasDerivAt_rpow_const (x := t) (p := α) (Or.inl ht.1.ne')).const_mul (B / α)
    rw [← mul_assoc,div_mul_cancel₀ _ hα.ne'] at hr
    exact (hd t ht).sub hr
  have hcont : ContinuousOn F (Icc 0 1) :=
    hc.sub (continuousOn_const.mul (continuousOn_id.rpow_const (fun _ _ => Or.inr hα.le)))
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hcont
    (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t ht).deriv]; exact sub_nonpos.mpr (hb t (by rwa [interior_Icc] at ht)))
  have h := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,Real.zero_rpow hα.ne',mul_zero,sub_zero,Real.one_rpow,mul_one] at h
  linarith

theorem increment_abs {f g : ℝ → ℝ} {α B : ℝ} (hα : 0 < α) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ B * t ^ (α - 1)) :
    |f 1 - f 0| ≤ B / α := by
  have h1 := increment hα hc hd (fun t ht => (le_abs_self _).trans (hb t ht))
  have h2 := increment (f := fun t => -f t) (g := fun t => -g t) hα hc.neg
    (fun t ht => (hd t ht).neg) (fun t ht => (neg_le_abs _).trans (hb t ht))
  exact abs_le.mpr ⟨by linarith,h1⟩

/-- For two points in the closed ball there is an averaging ball inside it
with radius half the distance and centre within four such radii of each point. -/
theorem common_ball {R : ℝ} (hR : 0 < R) {x y : V} (hx : x ∈ closedBall 0 R)
    (hy : y ∈ closedBall 0 R) :
    ∃ c : V, dist x c ≤ 4 * (dist x y / 2) ∧ dist y c ≤ 4 * (dist x y / 2) ∧
      closedBall c (dist x y / 2) ⊆ closedBall (0 : V) R := by
  let r := dist x y / 2
  have h0 : 0 ≤ r := div_nonneg dist_nonneg (by norm_num)
  have h : r ≤ R := by
    unfold r
    linarith [dist_triangle_right x y 0,mem_closedBall.mp hx,mem_closedBall.mp hy]
  let c := (1 - r/R) • x
  have hu : r/R ≤ 1 := (div_le_one hR).mpr h
  have hl : 0 ≤ r/R := div_nonneg h0 hR.le
  have hx' := mem_closedBall_zero_iff.mp hx
  have hxc : dist x c ≤ r := by
    rw [dist_eq_norm,show x - c = (r/R) • x by unfold c; rw [sub_smul,one_smul]; abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left hx' hl).trans_eq (div_mul_cancel₀ _ hR.ne')
  have hc : ‖c‖ ≤ R-r := by
    rw [show c = (1 - r/R) • x from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_mul_of_nonneg_left hx' (sub_nonneg.mpr hu)).trans_eq
      (by rw [sub_mul,one_mul,div_mul_cancel₀ _ hR.ne'])
  refine ⟨c,hxc.trans (by change r ≤ 4*r; linarith),?_,?_⟩
  · change dist y c ≤ 4*r
    have he : dist y x = 2*r := by rw [dist_comm]; unfold r; ring
    linarith [dist_triangle y x c]
  · intro v hv
    have hv' : dist v c ≤ r := mem_closedBall.mp hv
    rw [mem_closedBall]
    linarith [dist_triangle v c 0,dist_zero_right c]

end Elastic.Cone
