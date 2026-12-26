-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.JacobianAlgebra
public import Elastic.GapArcs

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

variable {y Y : Field 3} {U K : Set (Space 3)} {h : Space 3 → Space 3} {W : Density 3}

/-- A map and its weak gradient agree with their extension on the body. -/
def extendsField (Y y : Field 3) (U : Set (Space 3)) : Prop :=
  EqOn y.val Y.val U ∧ EqOn y.grad Y.grad U

theorem circle_estimates (hw : W1 W) (hy : admissible U h W y)
    (hvol : volumeFormula Y) (he : extendsField Y y U)
    (hco : ∀ K ⊆ U, MeasurableSet K → ∀ z, cylinderCoarea y K z) :
    regularCircles U y := by
  intro K hK hc z
  have hm := hc.measurableSet
  have ha := fun V hv => area_of_degree hvol (he.1.mono hK) (he.2.mono hK) hm (V := V) hv
  have hd := meas_jac hy hK
  have hp := ae_restrict_of_ae_restrict_of_subset hK (positive_jacobian hw hy)
  have hj := (measurable_circleJac hy.2.2.1 z).mono_measure (Measure.restrict_mono hK le_rfl)
  have hboth := jacobian_bounds hd hp ha z
  have hcz := hco K hK hm z
  exact ⟨cylindrical_of_full hcz,hj,hboth.mono (fun _ hx => hx.2),
    regular_of_area hcz hd hj (hp.and (hboth.mono (fun _ hx => hx.1))) ha hm⟩

def mass (y : Field 3) (K : Set (Space 3)) (f : Space 3 → ℝ≥0∞) (v : ℝ × ℝ) :=
  ∫⁻ x, f x ∂circleMeasure y K 0 v.1 v.2

theorem mass_bound (hco : cylinderCoarea y K 0) {f w : Space 3 → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict K))
    (hb : ∀ᵐ x ∂volume.restrict K, f x * circleJac y 0 x ≤ w x)
    {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ univ ×ˢ Ioi 0) :
    (∫⁻ v in Q, mass y K f v) ≤ ∫⁻ x in K, w x := by
  have hall := (hco f hf).2.2 univ MeasurableSet.univ
  rw [preimage_univ, setLIntegral_univ, setLIntegral_univ, radialPlane_eq] at hall
  exact (lintegral_mono_set hQ).trans (hall.le.trans (lintegral_mono_ae hb))

theorem gap_mass_bounds (hw : W1 W) (hy : admissible U h W y)
    (hvol : volumeFormula Y) (he : extendsField Y y U)
    (hK : K ⊆ U) (hm : MeasurableSet K) (hco : cylinderCoarea y K 0)
    {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ univ ×ˢ Ioi 0)
    {q s : ℝ} (hq : 1 < q) :
    ((∫⁻ v in Q, mass y K (fun x => circleJac y 0 x ^ (q-1)) v) ≤
      ∫⁻ x in U, ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) ∧
    ((∫⁻ v in Q, mass y K (fun x => volumeJac y x ^ (-s) * circleJac y 0 x ^ (-1:ℝ)) v) ≤
      ∫⁻ x in U, volumeJac y x ^ (-s)) := by
  have ha := fun V hv => area_of_degree hvol (he.1.mono hK) (he.2.mono hK) hm (V := V) hv
  have hd := meas_jac hy hK
  have hp := ae_restrict_of_ae_restrict_of_subset hK (positive_jacobian hw hy)
  have hj := (measurable_circleJac hy.2.2.1 0).mono_measure (Measure.restrict_mono hK le_rfl)
  have hboth := jacobian_bounds hd hp ha 0
  constructor
  · refine le_trans (mass_bound hco (hj.pow_const _) ?_ hQ) (lintegral_mono_set hK)
    filter_upwards [hboth] with x hx
    have eq := ENNReal.rpow_add_of_nonneg (x := circleJac y 0 x) (q-1) 1
      (by linarith) zero_le_one
    rw [sub_add_cancel, ENNReal.rpow_one] at eq
    rw [← eq]
    exact ENNReal.rpow_le_rpow hx.2 (by linarith)
  · refine le_trans (mass_bound hco ((hd.pow_const _).mul (hj.pow_const _)) ?_ hQ)
      (lintegral_mono_set hK)
    filter_upwards with x
    rw [Pi.mul_apply, ENNReal.rpow_neg_one, mul_assoc, mul_comm (circleJac y 0 x)⁻¹]
    exact mul_le_of_le_one_right (by positivity) (ENNReal.mul_inv_le_one _)

theorem gap_slice_estimate (hw : W1 W) (hy : admissible U h W y)
    (hvol : volumeFormula Y) (he : extendsField Y y U)
    (hK : K ⊆ U) (hm : MeasurableSet K) (hco : cylinderCoarea y K 0)
    {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ univ ×ˢ Ioi 0) (hQm : MeasurableSet Q)
    (hQ1 : ∀ v ∈ Q, v.2 ≤ 1)
    {q s e : ℝ} (hq : 1 < q) (hs : 0 < s) (hgap : MapsTo y.val K (gapRegion e)) :
    ∀ᵐ v ∂volume.restrict Q,
      circleMeasure y K 0 v.1 v.2 univ ^ (1+s+(1+s)/(q-1)) ≤
        mass y K (fun x => volumeJac y x ^ (-s) * circleJac y 0 x ^ (-1:ℝ)) v *
          ENNReal.ofReal (2*e) ^ s *
          mass y K (fun x => circleJac y 0 x ^ (q-1)) v ^ ((1+s)/(q-1)) := by
  have ha := fun V hv => area_of_degree hvol (he.1.mono hK) (he.2.mono hK) hm (V := V) hv
  have hd := meas_jac hy hK
  have hp := ae_restrict_of_ae_restrict_of_subset hK (positive_jacobian hw hy)
  have hj := (measurable_circleJac hy.2.2.1 0).mono_measure (Measure.restrict_mono hK le_rfl)
  have hboth := jacobian_bounds hd hp ha 0
  have hwidth := area_gap hco hd hj ha hm hgap
  have hreg := (hco _ hd).2.1.and ((hco _ hj).2.1.and hwidth)
  have hle : volume.restrict Q ≤ radialPlane := by
    rw [radialPlane_eq]
    exact Measure.restrict_mono hQ le_rfl
  have hgood : ∀ᵐ v ∂radialPlane, ∀ᵐ x ∂circleMeasure y K 0 v.1 v.2,
      0 < (y.grad x).det ∧ 0 < circleJac y 0 x ∧
        circleJac y 0 x ≤ ENNReal.ofReal ‖cof (y.grad x)‖ := by
    obtain ⟨N, hN, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp (hp.and hboth))
    let f := N.indicator (fun _ => (1 : ℝ≥0∞))
    have hcf := hco f (measurable_const.indicator hNm).aemeasurable
    have heq := hcf.2.2 univ MeasurableSet.univ
    rw [preimage_univ, setLIntegral_univ, setLIntegral_univ] at heq
    have hz : (∫⁻ x in K, f x * circleJac y 0 x) = 0 := by
      refine Eq.trans (lintegral_congr_ae ?_) (lintegral_zero (μ := volume.restrict K))
      filter_upwards [ae_iff.mpr (show volume.restrict K {x | ¬ x ∉ N} = 0 by simpa using hNz)]
        with x hx
      simp [f, hx]
    filter_upwards [(lintegral_eq_zero_iff' hcf.1).mp (heq.trans hz)] with v hv
    have hz' : circleMeasure y K 0 v.1 v.2 N = 0 := by
      simpa only [f, lintegral_indicator_const hNm, Pi.zero_apply, one_mul] using hv
    exact ae_iff.mpr (measure_mono_null hN hz')
  filter_upwards [ae_mono hle hreg, ae_mono hle hgood, ae_restrict_mem hQm] with v hv hx hvQ
  refine gap_fiber hv.1 hv.2.1 ?_ hq hs (hv.2.2.trans ?_)
  · filter_upwards [hx] with x hxx
    exact ⟨(ENNReal.ofReal_pos.mpr hxx.1).ne', ENNReal.ofReal_ne_top, hxx.2.1.ne',
      ENNReal.ofReal_ne_top⟩
  · exact mul_le_of_le_one_right (by positivity) (ENNReal.ofReal_le_one.mpr (hQ1 v hvQ))

end Elastic
