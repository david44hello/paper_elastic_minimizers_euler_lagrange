-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Pasting
public import Elastic.Plane
public import Elastic.Levels
public import Elastic.PlaneDatum

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace Elastic.Planar
abbrev V := Space 2

theorem bounded : Bornology.IsBounded square :=
  compact_square.isBounded.subset subset_closure

local instance : IsFiniteMeasure (volume.restrict square) :=
  ⟨by simpa using (show volume square < ∞ from bounded.measure_lt_top)⟩

structure Scalar where
  f : V → ℝ
  g : Fin 2 → V → ℝ
  cont : ContinuousOn f (closure square)
  lp : ∀ j, MemLp (g j) 2 (volume.restrict square)
  weak : ∀ j, weakPartial square f (g j) j

theorem Scalar.integrable (u : Scalar) : IntegrableOn u.f square :=
  (u.cont.integrableOn_compact compact_square).mono_set subset_closure

theorem Scalar.partial_integrable (u : Scalar) (j : Fin 2) : IntegrableOn (u.g j) square :=
  (u.lp j).integrable (by norm_num)

def sub (u v : Scalar) : Scalar where
  f x := u.f x - v.f x
  g j x := u.g j x - v.g j x
  cont := u.cont.sub v.cont
  lp j := (u.lp j).sub (v.lp j)
  weak := by
    intro j φ hφ
    have hp := hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 (volume.restrict square)
    have hdp : Continuous (fun x => fderiv ℝ φ x (basisVec j)) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd := hdp.memLp_top_of_hasCompactSupport
      (hφ.2.1.fderiv_apply ℝ (basisVec j)) (volume.restrict square)
    simp_rw [sub_mul]
    have hl (w : Scalar) : IntegrableOn (fun x => w.f x * fderiv ℝ φ x (basisVec j)) square :=
      w.integrable.mul_of_top_left hd
    have hr (w : Scalar) : IntegrableOn (fun x => w.g j x * φ x) square :=
      (w.partial_integrable j).mul_of_top_left hp
    rw [integral_sub (hl u) (hl v),integral_sub (hr u) (hr v), u.weak j φ hφ, v.weak j φ hφ]
    ring

def weight (f : ℝ → ℝ) (t : ℝ) := ∫ x in (0 : ℝ)..t, f x

theorem weight_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (weight f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem weight_smooth {f : ℝ → ℝ} (hf : Continuous f) : ContDiff ℝ 1 (weight f) := by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun x => (weight_deriv hf x).differentiableAt, hf.congr
    fun t => (weight_deriv hf t).deriv.symm⟩

def compose (u : Scalar) {f : ℝ → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hf₁ : ∀ x, f x ≤ 1) : Scalar where
  f := weight f ∘ u.f
  g j x := f (u.f x) * u.g j x
  cont := (weight_smooth hf).continuous.comp_continuousOn u.cont
  lp := by
    intro j
    have hm := hf.comp_aestronglyMeasurable u.integrable.aestronglyMeasurable
    refine (u.lp j).of_le (hm.mul (u.lp j).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hf₀ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf₁ _)
  weak := by
    intro j
    have hd : deriv (weight f) = f := funext fun t => (weight_deriv hf t).deriv
    have hw := weakPartial_scalar_comp square_open u.integrable.locallyIntegrableOn
      (u.partial_integrable j).locallyIntegrableOn (u.weak j) (weight_smooth hf)
      (L := 1) (fun t => by rw [hd,abs_of_nonneg (hf₀ _)]; exact hf₁ t)
    rw [hd] at hw
    exact hw

def coord {p : ℝ} (hp : 2 < p) {y : Field 2} (hy : positiveSquare p y) (i : Fin 2) :
    Scalar where
  f x := y.val x i
  g j x := y.grad x i j
  cont := (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp_continuousOn hy.1
  lp := by
    intro j
    have hm := hy.2.1.2.1.aestronglyMeasurable
    have h : MemLp y.grad (ENNReal.ofReal p) (volume.restrict square) := by
      rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr (by linarith : 0 < p)).ne'
        ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
      simpa only [ofReal_norm] using hy.2.2.1
    have hc : MemLp (fun x => y.grad x i j) (ENNReal.ofReal p) (volume.restrict square) :=
      h.of_le ((entryCLM i j).continuous.comp_aestronglyMeasurable hm)
        (Eventually.of_forall (fun x => Matrix.norm_apply_le_frobenius_norm (y.grad x) i j))
    exact hc.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp.le)
  weak := fun j φ hφ => hy.2.1.2.2 φ hφ i j

def wedge (u v : Scalar) (x : V) := u.g 0 x * v.g 1 x - u.g 1 x * v.g 0 x

theorem wedge_integrable (u v : Scalar) : IntegrableOn (wedge u v) square :=
  ((u.lp 0).integrable_mul (v.lp 1)).sub ((u.lp 1).integrable_mul (v.lp 0))

theorem wedge_coord {p : ℝ} (hp : 2 < p) {y : Field 2} (hy : positiveSquare p y) (x : V) :
    wedge (coord hp hy 0) (coord hp hy 1) x = (y.grad x).det := by
  rw [Matrix.det_fin_two]
  rfl

theorem wedge_compose (u v : Scalar) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hf₁ : ∀ x, f x ≤ 1) (hg₁ : ∀ x, g x ≤ 1)
    (x : V) :
    wedge (compose u hf hf₀ hf₁) (compose v hg hg₀ hg₁) x =
      wedge u v x * (f (u.f x) * g (v.f x)) := by
  simp only [wedge,compose]
  ring

end Elastic.Planar
