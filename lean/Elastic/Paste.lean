-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Confinement

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius
open Classical
def paste (U : Set (Space 3)) (y Y₀ : Field 3) : Field 3 :=
  ⟨U.piecewise y.val Y₀.val,U.piecewise y.grad Y₀.grad⟩

variable {U Q : Set (Space 3)} {h : Space 3 → Space 3}
  {y Y₀ : Field 3} {W : Density 3}

theorem paste_inside (U : Set (Space 3)) (y Y₀ : Field 3) : extendsField (paste U y Y₀) y U := by
  constructor <;> intro x hx <;> simp [paste, hx]

theorem paste_outside (U : Set (Space 3)) (y Y₀ : Field 3) : extendsField Y₀ (paste U y Y₀) Uᶜ := by
  constructor <;> intro x hx <;> simp [paste, show x ∉ U from hx]

theorem paste_continuous (hy : admissible U h W y) (hc : Continuous Y₀.val)
    (htrace : EqOn Y₀.val h (frontier U)) :
    Continuous (paste U y Y₀).val :=
  continuous_piecewise (fun _ hx => (hy.2.1 hx).trans (htrace hx).symm) hy.1 hc.continuousOn

theorem paste_inj_exterior (hi : InjOn Y₀.val Uᶜ) :
    InjOn (paste U y Y₀).val Uᶜ := by
  intro a ha b hb he
  have h := (paste_outside U y Y₀).1
  exact hi ha hb ((h ha).symm.trans (he.trans (h hb)))

theorem paste_fixed (hU : U ⊆ Q) (hfix : ∀ x ∉ Q, Y₀.val x = x) :
    ∀ x ∉ Q, (paste U y Y₀).val x = x :=
  fun x hx => ((paste_outside U y Y₀).1 (show x ∉ U from fun hu => hx (hU hu))).trans (hfix x hx)

theorem paste_positive (ho : IsOpen U) (hw : W1 W) (hy : admissible U h W y)
    (hp : ∀ᵐ x, 0 < (Y₀.grad x).det) :
    ∀ᵐ x, 0 < ((paste U y Y₀).grad x).det := by
  have h := (ae_restrict_iff' ho.measurableSet).mp (positive_jacobian hw hy)
  filter_upwards [h,hp] with x hx hx'
  by_cases hu : x ∈ U
  · rw [← (paste_inside U y Y₀).2 hu]; exact hx hu
  · rw [(paste_outside U y Y₀).2 hu]; exact hx'

theorem paste_jac_measurable (ho : IsOpen U) (hy : admissible U h W y)
    (hm : AEMeasurable (volumeJac Y₀) volume) :
    AEMeasurable (volumeJac (paste U y Y₀)) volume := by
  have hj := meas_jac hy (Subset.refl U)
  let f := hj.mk (volumeJac y)
  let g := hm.mk (volumeJac Y₀)
  refine ⟨U.piecewise f g, hj.measurable_mk.piecewise ho.measurableSet hm.measurable_mk, ?_⟩
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hj.ae_eq_mk,hm.ae_eq_mk] with x hx hx'
  by_cases hu : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hu]
    refine Eq.trans ?_ (hx hu)
    rw [volumeJac,volumeJac,← (paste_inside U y Y₀).2 hu]
  · rw [piecewise_eq_of_notMem _ _ _ hu]
    refine Eq.trans ?_ hx'
    rw [volumeJac,volumeJac,(paste_outside U y Y₀).2 hu]

theorem paste_integral {F : Mat 3 → ℝ≥0∞} (ho : IsOpen U) (hU : U ⊆ Q) :
    (∫⁻ x in Q, F ((paste U y Y₀).grad x)) ≤
      (∫⁻ x in U, F (y.grad x)) + ∫⁻ x in Q, F (Y₀.grad x) := by
  rw [← lintegral_add_compl _ ho.measurableSet]
  rw [Measure.restrict_restrict_of_subset hU, Measure.restrict_restrict ho.measurableSet.compl]
  refine add_le_add ?_ (le_trans ?_ (lintegral_mono_set (show Uᶜ ∩ Q ⊆ Q from inter_subset_right)))
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [← (paste_inside U y Y₀).2 hx]
  · refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (ae_restrict_mem ho.measurableSet.compl)] with x hx
    rw [(paste_outside U y Y₀).2 hx]

end Elastic
