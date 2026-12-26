-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Inputs.Published
public import Elastic.Targets

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

theorem square_open : IsOpen square := by
  unfold square
  simp only [ofPred_and]
  exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)

theorem datum_continuous : Continuous datum := by
  unfold datum
  fun_prop

theorem det_measurable {n : ℕ} {U : Set (Space n)} {y : Field n} (hy : sobolev U 1 y) :
    AEMeasurable (fun x => (y.grad x).det) (volume.restrict U) := by
  have hdet : Continuous (fun A : Mat n => A.det) := continuous_id.matrix_det
  exact (hdet.comp_aestronglyMeasurable hy.2.1.aestronglyMeasurable).aemeasurable

theorem positive_of_admissible {p s : ℝ} (hp : 2 < p) {y : Field 2}
    (hy : admissible square datum (planeDensity p s) y) : positiveSquare p y := by
  have hdet := det_measurable hy.2.2.1
  have hnorm : AEMeasurable (fun x => ‖y.grad x‖) (volume.restrict square) :=
    hy.2.2.1.2.1.aestronglyMeasurable.norm.aemeasurable
  have hmeas : AEMeasurable (fun x => planeDensity p s (y.grad x)) (volume.restrict square) := by
    unfold planeDensity
    refine ⟨fun x => if 0 < hdet.mk _ x then
        ENNReal.ofReal ((hnorm.mk _ x)^p + (hdet.mk _ x)^(-s)) else ⊤, ?_, ?_⟩
    · exact Measurable.ite (measurableSet_lt measurable_const hdet.measurable_mk)
        (((hnorm.measurable_mk.pow_const p).add
          (hdet.measurable_mk.pow_const (-s))).ennreal_ofReal) measurable_const
    · filter_upwards [hdet.ae_eq_mk, hnorm.ae_eq_mk] with x hx hx'
      rw [hx, hx']
  have hfin : (∫⁻ x in square, planeDensity p s (y.grad x)) < ∞ := hy.2.2.2
  have hpos : ∀ᵐ x ∂volume.restrict square, 0 < (y.grad x).det := by
    filter_upwards [ae_lt_top' hmeas hfin.ne] with x hx
    by_contra hn
    simp [planeDensity, hn] at hx
  refine ⟨hy.1, hy.2.2.1, lt_of_le_of_lt (lintegral_mono_ae ?_) hfin, hpos⟩
  filter_upwards [hpos] with x hx
  rw [planeDensity, ite_eq_left hx, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)]
  exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))

theorem jac_measurable {p : ℝ} {y : Field 2} (hy : positiveSquare p y) :
    AEMeasurable (volumeJac y) (volume.restrict square) := by
  exact (det_measurable hy.2.1).ennreal_ofReal

/-- An open part of the image missed by a comparison field is missed
everywhere. This uses the common trace and positivity almost everywhere. -/
theorem degree_avoidance (degree : Published.degreePlane) {p : ℝ} (hp : 2 < p)
    {y z : Field 2} (hy : positiveSquare p y) (hz : positiveSquare p z)
    (he : EqOn y.val z.val (frontier square))
    {V : Set (Space 2)} (hV : IsOpen V) (miss : ∀ x ∈ square, z.val x ∉ V) :
    ∀ x ∈ square, y.val x ∉ V := by
  have hempty : square ∩ z.val ⁻¹' V = ∅ := by
    exact eq_empty_of_forall_notMem (fun x hx => miss x hx.1 hx.2)
  have hzero := degree p hp y z hy hz he V hV.measurableSet
  rw [hempty, setLIntegral_empty] at hzero
  let S := square ∩ y.val ⁻¹' V
  have hopen : IsOpen S :=
    (hy.1.mono subset_closure).isOpen_inter_preimage square_open hV
  have hs : S ⊆ square := inter_subset_left
  have hmeas : AEMeasurable (volumeJac y) (volume.restrict S) :=
    (jac_measurable hy).mono_measure (Measure.restrict_mono hs le_rfl)
  have hz' : volumeJac y =ᵐ[volume.restrict S] 0 := (lintegral_eq_zero_iff' hmeas).mp hzero
  intro x hx hx'
  have hne : (volume : Measure (Space 2)).restrict S ≠ 0 :=
    mt Measure.restrict_eq_zero.mp (hopen.measure_pos volume ⟨x,hx,hx'⟩).ne'
  let _ := NeZero.mk hne
  obtain ⟨a, ha, hb⟩ := (hz'.and (ae_mono (Measure.restrict_mono hs le_rfl) hy.2.2.2)).exists
  exact (ENNReal.ofReal_pos.mpr hb).ne' ha

theorem pinned (degree : Published.degreePlane) {p s : ℝ} (hp : 2 < p)
    {z : Field 2} (hz : positiveSquare p z) (hzv : z.val = datum)
    {y : Field 2} (hy : admissible square datum (planeDensity p s) y)
    {x : Space 2} (hx : x ∈ square) (hzero : y.val x 0 = 0) : y.val x 1 = 0 := by
  let V : Set (Space 2) := {u | (u 0)^2 < |u 1|}
  have hV : IsOpen V := isOpen_lt (by fun_prop) (by fun_prop)
  have miss : ∀ a ∈ square, z.val a ∉ V := by
    intro a ha
    rw [hzv]
    change ¬ (a 0)^2 < |(a 0)^2 * a 1|
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact not_lt_of_ge (mul_le_of_le_one_right (sq_nonneg _) ha.2.le)
  have h := degree_avoidance degree hp (positive_of_admissible hp hy) hz
    (hzv.symm ▸ hy.2.1) hV miss x hx
  change ¬ (y.val x 0)^2 < |y.val x 1| at h
  simpa [hzero] using h

/-- A vertical perturbation with nonzero value at a pinned point has
infinite energy. The variation is assumed Sobolev before testing finiteness. -/
theorem vertical_variation (degree : Published.degreePlane) {p s : ℝ} (hp : 2 < p)
    {z : Field 2} (hz : positiveSquare p z) (hzv : z.val = datum)
    {y : Field 2} (hy : admissible square datum (planeDensity p s) y)
    {φ : Space 2 → Space 2} (hφ : test square φ) (horiz : ∀ x, φ x 0 = 0)
    (hmoves : ∃ x ∈ square, y.val x 0 = 0 ∧ φ x 1 ≠ 0)
    {τ : ℝ} (hτ : τ ≠ 0) (hw : sobolev square 1 (variation y τ φ)) :
    energy square (planeDensity p s) (variation y τ φ) = ⊤ := by
  by_contra he
  have hv : admissible square datum (planeDensity p s) (variation y τ φ) := by
    refine ⟨hy.1.add (hφ.1.continuous.continuousOn.const_smul τ), ?_, hw,
      lt_top_iff_ne_top.mpr he⟩
    intro x hx
    have hx' : x ∉ square := by
      simpa [square_open.interior_eq] using hx.2
    have hzero : φ x = 0 := by
      by_contra hn
      exact hx' (hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hn)))
    simp [variation, hzero, hy.2.1 hx]
  obtain ⟨x,hx,h0,h1⟩ := hmoves
  have hy1 := pinned degree hp hz hzv hy hx h0
  have hv0 : (variation y τ φ).val x 0 = 0 := by simp [variation, h0, horiz]
  have hv1 := pinned degree hp hz hzv hv hx hv0
  simp [variation, hy1, hτ, h1] at hv1

end Elastic
