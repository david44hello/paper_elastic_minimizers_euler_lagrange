-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Cylinder

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def radialMinor (A : Mat 3) (w : Space 2) : Space 3 :=
  WithLp.toLp 2 (fun j => w 0 * (cof A) 1 j - w 1 * (cof A) 0 j)

theorem radialMinor_le (A : Mat 3) (w : Space 2) (hw : ‖w‖ ≤ 1) :
    ‖radialMinor A w‖ ≤ ‖cof A‖ := by
  have hw' : w 0 ^ 2 + w 1 ^ 2 ≤ 1 := by
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using
      (sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have h (x y : ℝ) : (w 0 * y - w 1 * x)^2 ≤ x^2 + y^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ x^2+y^2),
      sq_nonneg (w 0 * x + w 1 * y)]
  simp only [radialMinor, PiLp.toLp_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact (h _ _).trans (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))

theorem radialMinor_dot (A : Mat 3) (w : Space 2) (k : Fin 3) :
    (∑ j, A k j * radialMinor A w j) =
      w 0 * (A.det • (1 : Mat 3)) k 1 - w 1 * (A.det • (1 : Mat 3)) k 0 := by
  rw [← Matrix.mul_adjugate A]
  simp only [Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [radialMinor, cof]
  ring

theorem radialMinor_ne_zero (A : Mat 3) (w : Space 2) (hd : 0 < A.det)
    (hw : ‖w‖ = 1) : radialMinor A w ≠ 0 := by
  intro hzero
  have h0 := radialMinor_dot A w 1
  have h1 := radialMinor_dot A w 0
  simp [hzero, hd.ne'] at h0 h1
  have hw0 : w = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  simp [hw0] at hw

theorem axis_null (z : Space 2) : volume {x : Space 3 | proj x = z} = 0 := by
  let S : Set (ℝ × ℂ) := univ ×ˢ {centreC z}
  have hm : MeasurableSet S := MeasurableSet.univ.prod (measurableSet_singleton _)
  have hh : volume S = 0 := by
    change ((volume : Measure ℝ).prod volume) (univ ×ˢ {centreC z}) = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  apply measure_mono_null _ ((split_preserving.measure_preimage hm.nullMeasurableSet).trans hh)
  intro x hx
  refine ⟨mem_univ _, ?_⟩
  change horiz x = centreC z
  rw [← (show proj x = z from hx)]
  rfl

theorem avoids_axis {y : Field 3} {K : Set (Space 3)}
    (hd : AEMeasurable (volumeJac y) (volume.restrict K))
    (hp : ∀ᵐ x ∂volume.restrict K, 0 < (y.grad x).det)
    (harea : ∀ V : Set (Space 3), MeasurableSet V →
      (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V)
    (z : Space 2) : ∀ᵐ x ∂volume.restrict K, proj (y.val x) ≠ z := by
  let V := {x : Space 3 | proj x = z}
  have hm : MeasurableSet V := (isClosed_eq (by unfold proj; fun_prop)
    (continuous_const (y := z))).measurableSet
  have hz := (harea V hm).trans (axis_null z).le
  have hac := withDensity_absolutelyContinuous' hd
    (hp.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  have hn : (volume.restrict K) (y.val ⁻¹' V) = 0 := by
    apply hac
    rw [withDensity_apply']
    exact nonpos_iff_eq_zero.mp hz
  rw [ae_iff]
  simp only [not_not]
  exact hn

theorem radial_norm {v : Space 3} {z : Space 2} (h : proj v ≠ z) :
    ‖radial z v‖ = 1 := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [radial, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]

theorem jacobian_bounds {y : Field 3} {K : Set (Space 3)}
    (hd : AEMeasurable (volumeJac y) (volume.restrict K))
    (hp : ∀ᵐ x ∂volume.restrict K, 0 < (y.grad x).det)
    (harea : ∀ V : Set (Space 3), MeasurableSet V →
      (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V)
    (z : Space 2) : ∀ᵐ x ∂volume.restrict K, 0 < circleJac y z x ∧
        circleJac y z x ≤ ENNReal.ofReal ‖cof (y.grad x)‖ := by
  filter_upwards [avoids_axis hd hp harea z, hp] with x hx hdet
  have hw := radial_norm hx
  exact ⟨ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr
    (radialMinor_ne_zero _ _ hdet hw)), ENNReal.ofReal_le_ofReal (radialMinor_le _ _ hw.le)⟩

theorem measurable_circleJac {U : Set (Space 3)} {y : Field 3} (hy : sobolev U 1 y)
    (z : Space 2) : AEMeasurable (circleJac y z) (volume.restrict U) := by
  have hf : AEMeasurable y.val (volume.restrict U) := hy.1.aemeasurable
  have hr : AEMeasurable (fun x => radial z (y.val x)) (volume.restrict U) := by
    unfold radial proj
    fun_prop
  have hC : Continuous (fun p : Mat 3 × Space 2 => ‖radialMinor p.1 p.2‖) := by
    unfold radialMinor cof
    fun_prop
  exact (hC.comp_aestronglyMeasurable
    (hy.2.1.aestronglyMeasurable.prodMk hr.aestronglyMeasurable)).aemeasurable.ennreal_ofReal

end Elastic
