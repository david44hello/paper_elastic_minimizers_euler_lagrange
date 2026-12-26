-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Family
public import Elastic.Cylinder

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The length of the part in `V` of the circle with height `v.1`, radius `v.2` and centre `z`. -/
def circleLength (z : Space 2) (V : Set (Space 3)) (v : ℝ × ℝ) : ℝ≥0∞ :=
  (μH[1] : Measure (Space 3)) (V ∩ {x | cyl z x = v})

theorem jac_id (x : Space 3) : jac (id : Space 3 → Space 3) x = 1 := by
  ext i j
  simp [jac, basisVec, Matrix.one_apply]

/-- The identity is a Sobolev field on every ball. -/
theorem sobolev_id (r : ℝ) : sobolev (ball (0 : Space 3) r) 1 (smoothField id) := by
  have hf : IsFiniteMeasure (volume.restrict (ball (0 : Space 3) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine ⟨MemLp.of_bound continuous_id.aestronglyMeasurable r ?_, ?_,
    weakGradient_smoothField _ contDiff_id⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (mem_ball_zero_iff.mp hx).le
  · have h : (smoothField (id : Space 3 → Space 3)).grad = fun _ => 1 := funext jac_id
    rw [h]
    exact memLp_const _

/-- Away from the axis the radial direction is a unit vector. -/
theorem norm_radial {z : Space 2} {x : Space 3} (h : 0 < (cyl z x).2) : ‖radial z x‖ = 1 := by
  have h' : ‖proj x - z‖ ≠ 0 := by
    rw [← dist_eq_norm]
    exact h.ne'
  rw [radial, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h']

/-- The map to height and radius has Jacobian one away from the axis. -/
theorem norm_minors_id {z : Space 2} {x : Space 3} (h : 0 < (cyl z x).2) :
    ‖minors (cylGrad (smoothField id) z x)‖ = 1 := by
  have hg : (smoothField (id : Space 3 → Space 3)).grad x = 1 := jac_id x
  have hr : ‖radial z x‖ = 1 := norm_radial h
  rw [cylGrad, cylindrical_minors, hg, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq]
  have hs := EuclideanSpace.real_norm_sq_eq (radial z x)
  rw [hr, Fin.sum_univ_two] at hs
  simp only [radialMinor, cof, Matrix.adjugate_one, Matrix.transpose_one, Fin.sum_univ_three]
  simp [smoothField]
  linarith

theorem radialPlane_restrict {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hpos : E ⊆ univ ×ˢ Ioi 0) : radialPlane.restrict E = volume.restrict E := by
  rw [radialPlane_eq, Measure.restrict_restrict hE, inter_eq_self_of_subset_left hpos]

/-- The coarea formula for the identity on a ball. -/
theorem circleLength_ball (hc : Published.coareaSpace) (z : Space 2) (r : ℝ)
    {V : Set (Space 3)} (hV : MeasurableSet V) :
    AEMeasurable (circleLength z (V ∩ ball 0 r)) radialPlane ∧
      ∀ E : Set (ℝ × ℝ), MeasurableSet E → E ⊆ univ ×ˢ Ioi 0 →
        volume (cyl z ⁻¹' E ∩ (V ∩ ball 0 r)) =
          ∫⁻ v in E, circleLength z (V ∩ ball 0 r) v := by
  have hf : IsFiniteMeasure (volume.restrict (ball (0 : Space 3) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hgrad : (smoothField (id : Space 3 → Space 3)).grad = fun _ => 1 := funext jac_id
  have hmem : MemLp (smoothField (id : Space 3 → Space 3)).grad (ENNReal.ofReal 3)
      (volume.restrict (ball 0 r)) := by
    rw [hgrad]
    exact memLp_const _
  obtain ⟨hcont, hweak, _, hD, hLp⟩ :=
    cylinder_coarea_data isOpen_ball continuous_id.continuousOn (sobolev_id r) hmem z
  have hK : MeasurableSet (V ∩ ball (0 : Space 3) r) := hV.inter measurableSet_ball
  obtain ⟨hm, _, he⟩ := hc (ball 0 r) isOpen_ball 3 (by norm_num) _ _ hcont
    (fun _ _ => dist_nonneg) hweak hD hLp (V ∩ ball 0 r) inter_subset_right hK
    (fun _ => 1) aemeasurable_const
  have hl : (fun v => ∫⁻ _, 1 ∂sliceMeasure
      (fun x => cylMap z ((smoothField id).val x)) (V ∩ ball 0 r) v) =
      circleLength z (V ∩ ball 0 r) := by
    funext v
    rw [lintegral_one, sliceMeasure, Measure.restrict_apply_univ]
    rfl
  rw [hl] at hm
  refine ⟨hm, fun E hE hpos => ?_⟩
  have h := he E hE
  have hpre : pairMap (fun x => cylMap z ((smoothField id).val x)) ⁻¹' E = cyl z ⁻¹' E := rfl
  have hmE : MeasurableSet (cyl z ⁻¹' E) := (continuous_cyl z).measurable hE
  have hone : (∫⁻ x in cyl z ⁻¹' E, 1 * ENNReal.ofReal ‖minors (cylGrad (smoothField id) z x)‖
      ∂volume.restrict (V ∩ ball 0 r)) = volume (cyl z ⁻¹' E ∩ (V ∩ ball 0 r)) := by
    rw [setLIntegral_congr_fun hmE (g := fun _ => 1) (fun x hx => by
      simp only [norm_minors_id (hpos hx).2, ENNReal.ofReal_one, mul_one]),
      setLIntegral_one, Measure.restrict_apply hmE]
  rw [hpre, hone, radialPlane_restrict hE hpos] at h
  rw [← h]
  exact lintegral_congr fun v => congrFun hl v

theorem monotone_truncation (V : Set (Space 3)) :
    Monotone fun n : ℕ => V ∩ ball (0 : Space 3) n :=
  fun _ _ h => inter_subset_inter_right _ (ball_subset_ball (Nat.cast_le.mpr h))

theorem iUnion_truncation (V : Set (Space 3)) : ⋃ n : ℕ, V ∩ ball (0 : Space 3) n = V := by
  rw [← inter_iUnion, iUnion_ball_nat, inter_univ]

theorem circleLength_iSup (z : Space 2) (V : Set (Space 3)) (v : ℝ × ℝ) :
    circleLength z V v = ⨆ n : ℕ, circleLength z (V ∩ ball 0 n) v := by
  have hm : Monotone fun n : ℕ => (V ∩ ball (0 : Space 3) n) ∩ {x | cyl z x = v} :=
    fun _ _ h => inter_subset_inter_left _ (monotone_truncation V h)
  unfold circleLength
  rw [← hm.measure_iUnion, ← iUnion_inter, iUnion_truncation]

/-- The length of the part of a circle in a Borel set is measurable in height and radius. -/
theorem circleLength_aemeasurable (hc : Published.coareaSpace) (z : Space 2)
    {V : Set (Space 3)} (hV : MeasurableSet V) : AEMeasurable (circleLength z V) radialPlane := by
  rw [show circleLength z V = fun v => ⨆ n : ℕ, circleLength z (V ∩ ball 0 n) v from
    funext (circleLength_iSup z V)]
  exact AEMeasurable.iSup fun n => (circleLength_ball hc z n hV).1

/-- The volume of a Borel set is the integral of the lengths of its circular sections. -/
theorem volume_circleLength (hc : Published.coareaSpace) (z : Space 2)
    {V : Set (Space 3)} (hV : MeasurableSet V) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E)
    (hpos : E ⊆ univ ×ˢ Ioi 0) :
    volume (cyl z ⁻¹' E ∩ V) = ∫⁻ v in E, circleLength z V v := by
  have hm : Monotone fun n : ℕ => cyl z ⁻¹' E ∩ (V ∩ ball (0 : Space 3) n) :=
    fun _ _ h => inter_subset_inter_right _ (monotone_truncation V h)
  have hv : volume (cyl z ⁻¹' E ∩ V) =
      ⨆ n : ℕ, volume (cyl z ⁻¹' E ∩ (V ∩ ball (0 : Space 3) n)) := by
    rw [← hm.measure_iUnion, ← inter_iUnion, iUnion_truncation]
  rw [hv, lintegral_congr (circleLength_iSup z V), lintegral_iSup']
  · exact iSup_congr fun n => (circleLength_ball hc z n hV).2 E hE hpos
  · intro n
    rw [← radialPlane_restrict hE hpos]
    exact (circleLength_ball hc z n hV).1.restrict
  · exact ae_of_all _ fun v _ _ h =>
      measure_mono (inter_subset_inter_left _ (monotone_truncation V h))

/-- Almost every circular section is at most as long as the full circle. -/
theorem circleLength_le (hc : Published.coareaSpace) (z : Space 2)
    {V : Set (Space 3)} (hV : MeasurableSet V) :
    ∀ᵐ v ∂radialPlane, circleLength z V v ≤ ENNReal.ofReal (2 * Real.pi * v.2) := by
  have hP : MeasurableSet (univ ×ˢ Ioi 0 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  let _ : SigmaFinite radialPlane := by rw [radialPlane_eq]; infer_instance
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (circleLength_aemeasurable hc z hV) ?_
  intro S hS _
  have hE : MeasurableSet (S ∩ univ ×ˢ Ioi 0) := hS.inter hP
  rw [radialPlane_eq, Measure.restrict_restrict hS,
    ← volume_circleLength hc z hV hE inter_subset_right]
  refine (measure_mono inter_subset_left).trans (le_of_eq ?_)
  rw [volume_cyl z hE inter_subset_right]
  exact lintegral_congr fun v => (ENNReal.ofReal_mul (by positivity)).symm

end Elastic
