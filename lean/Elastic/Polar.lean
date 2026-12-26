-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Slices

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The horizontal part of a point as a complex number. -/
def horiz (x : Space 3) : ℂ := ⟨x 0, x 1⟩

/-- The horizontal part of a centre as a complex number. -/
def centreC (z : Space 2) : ℂ := ⟨z 0, z 1⟩

/-- The points whose angle around the vertical axis through `z` lies in `A`. -/
def angleSector (z : Space 2) (A : Set ℝ) : Set (Space 3) :=
  {x | Complex.arg (horiz x - centreC z) ∈ A}

theorem cyl_eq (z : Space 2) (x : Space 3) :
    cyl z x = (x 2, ‖horiz x - centreC z‖) := by
  have h : dist (proj x) z = ‖horiz x - centreC z‖ := by
    rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [Fin.sum_univ_two, proj, horiz, centreC, Real.dist_eq, sq_abs, ← pow_two]
  simp [cyl, h]

/-- Splitting off the height preserves the volume. -/
theorem split_preserving :
    MeasurePreserving (fun x : Space 3 => (x 2, horiz x)) volume volume := by
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving
      (Prod.map (id : ℝ → ℝ) Complex.measurableEquivPi.symm) volume volume :=
    (MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi.symm
  have h := h3.comp (h2.comp h1)
  have he : (fun x : Space 3 => (x 2, horiz x)) =
      Prod.map (id : ℝ → ℝ) Complex.measurableEquivPi.symm ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2 ∘ @WithLp.ofLp 2 (Fin 3 → ℝ) := by
    funext x
    refine Prod.ext rfl ?_
    apply Complex.ext <;>
      simp [horiz, Complex.measurableEquivPi, MeasurableEquiv.piFinSuccAbove,
        Fin.insertNthEquiv, Fin.removeNth, Fin.succAbove]
  rw [he]
  exact h

/-- Polar coordinates around a vertical axis, for an arbitrary set of angles. -/
theorem volume_cyl_sector (z : Space 2) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hpos : E ⊆ univ ×ˢ Ioi 0) {A : Set ℝ} (hA : MeasurableSet A) :
    volume (cyl z ⁻¹' E ∩ angleSector z A) =
      ∫⁻ v in E, volume (A ∩ Ioo (-Real.pi) Real.pi) * ENNReal.ofReal v.2 := by
  let S : Set (ℝ × ℂ) :=
    {p | (p.1, ‖p.2 - centreC z‖) ∈ E ∧ Complex.arg (p.2 - centreC z) ∈ A}
  have hS : MeasurableSet S := by
    have hr : Measurable fun p : ℝ × ℂ => (p.1, ‖p.2 - centreC z‖) := by fun_prop
    have ht : Measurable fun p : ℝ × ℂ => Complex.arg (p.2 - centreC z) :=
      Complex.measurable_arg.comp (by fun_prop)
    exact (hr hE).inter (ht hA)
  have hpre : cyl z ⁻¹' E ∩ angleSector z A = (fun x : Space 3 => (x 2, horiz x)) ⁻¹' S := by
    ext x
    simp [S, angleSector, cyl_eq]
  have hslice : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) =
      ∫⁻ r, E.indicator
        (fun v => volume (A ∩ Ioo (-Real.pi) Real.pi) * ENNReal.ofReal v.2) (t, r) := by
    intro t
    let f : ℂ → ℝ≥0∞ :=
      fun w => E.indicator 1 (t, ‖w‖) * A.indicator 1 (Complex.arg w)
    have h0 : volume (Prod.mk t ⁻¹' S) = ∫⁻ w, f w := by
      rw [← lintegral_indicator_one (measurable_prodMk_left hS),
        ← lintegral_sub_right_eq_self f (centreC z)]
      refine lintegral_congr fun w => ?_
      by_cases h1 : (t, ‖w - centreC z‖) ∈ E <;>
        by_cases h2 : Complex.arg (w - centreC z) ∈ A <;>
        simp [f, S, indicator, h1, h2]
    have hm : Measurable fun r : ℝ => (E.indicator 1 (t, r) : ℝ≥0∞) :=
      (measurable_one.indicator hE).comp measurable_prodMk_left
    have ha : Measurable (A.indicator 1 : ℝ → ℝ≥0∞) := measurable_one.indicator hA
    rw [h0, ← Complex.lintegral_comp_polarCoord_symm f]
    have h1 : (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p)) =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          (ENNReal.ofReal p.1 * E.indicator 1 (t, p.1)) * A.indicator 1 p.2 := by
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      have hr' : 0 < r := hr
      have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hr']
      have hg : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := by
        rw [Complex.polarCoord_symm_apply]
        simpa using Complex.arg_mul_cos_add_sin_mul_I hr' ⟨hθ.1, hθ.2.le⟩
      simp only [f, hn, hg, smul_eq_mul, mul_assoc]
    rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (f := fun r : ℝ => ENNReal.ofReal r * E.indicator 1 (t, r))
        (g := A.indicator 1) (by fun_prop) ha.aemeasurable,
      lintegral_indicator_one hA, Measure.restrict_apply hA,
      ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r => ?_
    by_cases h : (t, r) ∈ E
    · have hr : r ∈ Ioi (0 : ℝ) := (hpos h).2
      simp [indicator, h, mem_Ioi.mp hr, mul_comm]
    · simp [indicator, h]
  rw [hpre, split_preserving.measure_preimage hS.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hS, ← lintegral_indicator hE,
    Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ (by
      exact ((measurable_const.mul (by fun_prop)).indicator hE).aemeasurable)]
  exact lintegral_congr hslice

/-- The volume of a set that is described by the height and the distance from the
vertical axis through `z`. -/
theorem volume_cyl (z : Space 2) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hpos : E ⊆ univ ×ˢ Ioi 0) :
    volume (cyl z ⁻¹' E) =
      ∫⁻ v in E, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal v.2 := by
  have h := volume_cyl_sector z hE hpos MeasurableSet.univ
  have hs : angleSector z univ = univ := by ext; simp [angleSector]
  rw [hs, inter_univ, univ_inter, Real.volume_Ioo] at h
  rw [h, show Real.pi - -Real.pi = 2 * Real.pi by ring]

/-- Integrate the arc bound `max (2 e) 0 * r` over positive radii and heights in E. -/
theorem volume_cyl_gap (e : ℝ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hpos : E ⊆ univ ×ˢ Ioi 0) :
    volume (cyl 0 ⁻¹' E ∩
        {x : Space 3 | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| ≤ e}) ≤
      ∫⁻ v in E, ENNReal.ofReal (2 * e) * ENNReal.ofReal v.2 := by
  have hs : {x : Space 3 | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| ≤ e} =
      angleSector 0 (Icc (-e) e) := by
    ext x
    have hx : horiz x - centreC 0 = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [horiz, centreC]
    simp only [angleSector, mem_ofPred_eq, hx, mem_Icc, abs_le]
  rw [hs, volume_cyl_sector 0 hE hpos measurableSet_Icc]
  refine lintegral_mono fun v => mul_le_mul_left ?_ _
  refine (measure_mono inter_subset_left).trans ?_
  rw [Real.volume_Icc, show e - -e = 2 * e by ring]

end Elastic
