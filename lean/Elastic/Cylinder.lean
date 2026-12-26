-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Consequences
public import Elastic.Proper
public import Elastic.Polar

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def cylinderCoarea (y : Field 3) (K : Set (Space 3)) (z : Space 2) : Prop :=
  ∀ f : Space 3 → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
    AEMeasurable (fun v : ℝ × ℝ => ∫⁻ x, f x ∂circleMeasure y K z v.1 v.2) radialPlane ∧
    (∀ᵐ v ∂radialPlane, AEMeasurable f (circleMeasure y K z v.1 v.2)) ∧
    ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      (∫⁻ v in S, ∫⁻ x, f x ∂circleMeasure y K z v.1 v.2 ∂radialPlane) =
      ∫⁻ x in (cyl z ∘ y.val) ⁻¹' S, f x * circleJac y z x ∂volume.restrict K

theorem radialPlane_eq :
    radialPlane = volume.restrict (univ ×ˢ Ioi (0:ℝ) : Set (ℝ × ℝ)) := by
  change (volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ))) =
    ((volume : Measure ℝ).prod volume).restrict _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

variable {y : Field 3} {K : Set (Space 3)} {z : Space 2}

theorem cylindrical_of_full (h : cylinderCoarea y K z) : cylindrical y K z := by
  intro f hf
  obtain ⟨hm,_,hs⟩ := h f hf
  refine ⟨hm, ?_⟩
  intro S hS
  have hpre : (cyl z ∘ y.val) ⁻¹' (S ×ˢ univ) = height y ⁻¹' S := by
    ext x
    simp [height,cyl]
  have hh := hs _ (hS.prod MeasurableSet.univ)
  unfold radialPlane at hh hm
  rw [hpre, setLIntegral_prod _ hm.restrict] at hh
  rw [show (∫⁻ t in S, ∫⁻ r in Ioi 0, ∫⁻ x, f x ∂circleMeasure y K z t r) =
    (∫⁻ t in S, ∫⁻ r in univ, ∫⁻ x, f x ∂circleMeasure y K z t r ∂volume.restrict (Ioi 0)) by
    simp only [setLIntegral_univ]]
  exact hh

/-- The area bound follows by restricting the full degree formula to K.
No global injectivity is needed. -/
theorem area_of_degree {Y : Field 3}
    (hvol : ∀ S : Set (Space 3), MeasurableSet S →
      (volume.withDensity (volumeJac Y)) (Y.val ⁻¹' S) = volume S)
    (he : EqOn y.val Y.val K) (hg : EqOn y.grad Y.grad K)
    (hm : MeasurableSet K) {V : Set (Space 3)} (hv : MeasurableSet V) :
    (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V := by
  rw [← hvol _ hv, withDensity_apply', Measure.restrict_restrict' hm]
  have hp : y.val ⁻¹' V ∩ K ⊆ Y.val ⁻¹' V := by
    intro x hx
    exact mem_preimage.mpr ((he hx.2) ▸ (show y.val x ∈ V from hx.1))
  refine le_trans ?_ (lintegral_mono_set hp)
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right
    (ae_restrict_mem hm)] with x hx
  rw [volumeJac, volumeJac, hg hx]

theorem continuous_cyl (z : Space 2) : Continuous (cyl z) := by
  unfold cyl proj
  fun_prop

/-- Compare the integral on almost every fibre with the polar measure
of the relevant part of a target circle. -/
theorem area_cylinder (hco : cylinderCoarea y K z)
    (hd : AEMeasurable (volumeJac y) (volume.restrict K))
    (hj : AEMeasurable (circleJac y z) (volume.restrict K))
    (harea : ∀ V : Set (Space 3), MeasurableSet V →
      (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V)
    {V : Set (Space 3)} (hv : MeasurableSet V) (hsub : MapsTo y.val K V)
    (hmK : MeasurableSet K) {m : ℝ × ℝ → ℝ≥0∞}
    (hpolar : ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ univ ×ˢ Ioi 0 →
      volume (cyl z ⁻¹' E ∩ V) ≤ ∫⁻ v in E, m v) :
    ∀ᵐ v ∂radialPlane, (∫⁻ x, volumeJac y x / circleJac y z x
      ∂circleMeasure y K z v.1 v.2) ≤ m v := by
  let f := fun x => volumeJac y x / circleJac y z x
  obtain ⟨hm,_,he⟩ := hco f (hd.div hj)
  have hP : MeasurableSet (univ ×ˢ Ioi 0 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  let _ : SigmaFinite radialPlane := by rw [radialPlane_eq]; infer_instance
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hm ?_
  intro S hS _
  rw [radialPlane_eq, Measure.restrict_restrict hS]
  let E := S ∩ (univ ×ˢ Ioi 0)
  have hE : MeasurableSet E := hS.inter hP
  have hh := he E hE
  rw [radialPlane_eq, Measure.restrict_restrict hE,
    inter_eq_self_of_subset_left (show E ⊆ univ ×ˢ Ioi 0 from inter_subset_right)] at hh
  refine hh.le.trans (le_trans ?_ ((harea _ (((continuous_cyl z).measurable hE).inter hv)).trans
    (hpolar E hE inter_subset_right)))
  rw [Measure.restrict_restrict' hmK, Measure.restrict_restrict' hmK]
  have hsub' : (cyl z ∘ y.val) ⁻¹' E ∩ K ⊆ y.val ⁻¹' (cyl z ⁻¹' E ∩ V) ∩ K :=
    fun _ hx => ⟨⟨hx.1,hsub hx.2⟩,hx.2⟩
  refine le_trans ?_ (lintegral_mono_set hsub')
  refine lintegral_mono (fun x => ?_)
  unfold f
  rw [div_eq_mul_inv, mul_assoc, mul_comm (circleJac y z x)⁻¹]
  exact mul_le_of_le_one_right (by positivity) (ENNReal.mul_inv_le_one _)

theorem regular_of_area (hco : cylinderCoarea y K z)
    (hd : AEMeasurable (volumeJac y) (volume.restrict K))
    (hj : AEMeasurable (circleJac y z) (volume.restrict K))
    (hp : ∀ᵐ x ∂volume.restrict K, 0 < (y.grad x).det ∧ 0 < circleJac y z x)
    (harea : ∀ V : Set (Space 3), MeasurableSet V →
      (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V)
    (hmK : MeasurableSet K) :
    ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K z t r := by
  have hall := ((hco _ hd).2.1).and (((hco _ hj).2.1).and
    (area_cylinder hco hd hj harea MeasurableSet.univ (mapsTo_univ _ _) hmK
      (m := fun v => ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal v.2)
      (by intro E hE hpos; rw [inter_univ, volume_cyl z hE hpos])))
  have hae := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := volume.restrict (Ioi (0:ℝ))) hall
  filter_upwards [hae, circle_null_transfer (cylindrical_of_full hco) hp] with t ht ht'
  filter_upwards [ht,ht'] with r hr hr'
  refine ⟨hr.1,hr.2.1,?_,hr.2.2⟩
  filter_upwards [hr'] with x hx
  exact ⟨(ENNReal.ofReal_pos.mpr hx.1).ne', ENNReal.ofReal_ne_top, hx.2.ne',
    ENNReal.ofReal_ne_top⟩

def gapRegion (e : ℝ) : Set (Space 3) :=
  {x | |Complex.arg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)| ≤ e}

theorem area_gap (hco : cylinderCoarea y K 0)
    (hd : AEMeasurable (volumeJac y) (volume.restrict K))
    (hj : AEMeasurable (circleJac y 0) (volume.restrict K))
    (harea : ∀ V : Set (Space 3), MeasurableSet V →
      (∫⁻ x in y.val ⁻¹' V, volumeJac y x ∂volume.restrict K) ≤ volume V)
    {e : ℝ} (hmK : MeasurableSet K) (hsub : MapsTo y.val K (gapRegion e)) :
    ∀ᵐ v ∂radialPlane, (∫⁻ x, volumeJac y x / circleJac y 0 x
      ∂circleMeasure y K 0 v.1 v.2) ≤ ENNReal.ofReal (2*e) * ENNReal.ofReal v.2 := by
  have hv : MeasurableSet (gapRegion e) := by
    apply measurableSet_le _ measurable_const
    fun_prop
  exact area_cylinder hco hd hj harea hv hsub hmK
    (m := fun v => ENNReal.ofReal (2*e) * ENNReal.ofReal v.2)
    (fun _ => volume_cyl_gap e)

end Elastic
