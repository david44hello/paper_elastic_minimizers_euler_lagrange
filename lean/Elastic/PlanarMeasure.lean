-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PlanarWedge

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius
namespace Elastic.Planar

def mass (y : Field 2) : Measure V :=
  (volume.restrict square).withDensity (volumeJac y)

def imageMass (y : Field 2) : Measure V := (mass y).map y.val

variable {p : ℝ} {y z : Field 2}

theorem meas_val (hy : positiveSquare p y) : AEMeasurable y.val (volume.restrict square) :=
  (hy.1.mono subset_closure).aemeasurable square_open.measurableSet

theorem meas_mass (hy : positiveSquare p y) : AEMeasurable y.val (mass y) :=
  (meas_val hy).mono_ac (withDensity_absolutelyContinuous _ _)

theorem mass_finite (hp : 2 < p) (hy : positiveSquare p y) : IsFiniteMeasure (mass y) := by
  have hi : Integrable (fun x => (y.grad x).det) (volume.restrict square) := by
    simp_rw [← wedge_coord hp hy]
    exact wedge_integrable _ _
  constructor
  rw [mass,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  exact hi.lintegral_lt_top

theorem image_finite (hp : 2 < p) (hy : positiveSquare p y) : IsFiniteMeasure (imageMass y) := by
  let _ := mass_finite hp hy
  unfold imageMass
  infer_instance

theorem imageMass_apply (hy : positiveSquare p y) {S : Set V} (hs : MeasurableSet S) :
    imageMass y S = ∫⁻ x in square ∩ y.val ⁻¹' S, volumeJac y x := by
  rw [imageMass,Measure.map_apply_of_aemeasurable (meas_mass hy) hs,mass]
  have hm := (meas_val hy).nullMeasurableSet_preimage hs
  rw [withDensity_apply₀ _ hm,Measure.restrict_restrict₀ hm,inter_comm]

theorem test_image (hp : 2 < p) (hy : positiveSquare p y)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x) (hf₁ : ∀ x, f x ≤ 1) (hg₁ : ∀ x, g x ≤ 1) :
    (∫ z, f (z 0) * g (z 1) ∂imageMass y) =
    ∫ x in square, wedge (compose (coord hp hy 0) hf hf₀ hf₁)
      (compose (coord hp hy 1) hg hg₀ hg₁) x := by
  have hc : Continuous (fun z : V => f (z 0) * g (z 1)) := by fun_prop
  rw [imageMass,integral_map (meas_mass hy) hc.aestronglyMeasurable,mass,
    integral_withDensity_eq_integral_toReal_smul₀ (jac_measurable hy)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hy.2.2.2] with x hx
  rw [wedge_compose,wedge_coord,volumeJac,ENNReal.toReal_ofReal hx.le]
  rfl

/-- The integral of the two-by-two determinant depends only on the two boundary traces.
Subtract one field at a time to reduce to the zero trace case. -/
theorem wedge_boundary
    (zero : ∀ u v : Scalar, EqOn u.f 0 (frontier square) →
      (∫ x in square, u.g 0 x * v.g 1 x) = ∫ x in square, u.g 1 x * v.g 0 x)
    {u v w t : Scalar} (huw : EqOn u.f w.f (frontier square))
    (hvt : EqOn v.f t.f (frontier square)) :
    (∫ x in square, wedge u v x) = ∫ x in square, wedge w t x := by
  have hz (a b c : Scalar) (he : EqOn a.f b.f (frontier square)) :
      (∫ x in square, wedge (sub a b) c x) = 0 := by
    have hi (i j : Fin 2) :
        IntegrableOn (fun x => (sub a b).g i x * c.g j x) square :=
      ((sub a b).lp i).integrable_mul (c.lp j)
    unfold wedge
    rw [integral_sub (hi 0 1) (hi 1 0),zero _ _ (fun x hx => sub_eq_zero.mpr (he hx)),sub_self]
  have hf (x : V) : wedge u v x - wedge w t x =
      wedge (sub u w) v x - wedge (sub v t) w x := by
    simp only [wedge,sub]
    ring
  apply sub_eq_zero.mp
  rw [← integral_sub (wedge_integrable u v) (wedge_integrable w t)]
  simp_rw [hf]
  rw [integral_sub (wedge_integrable _ _) (wedge_integrable _ _),hz u w v huw,hz v t w hvt,sub_self]

end Elastic.Planar
