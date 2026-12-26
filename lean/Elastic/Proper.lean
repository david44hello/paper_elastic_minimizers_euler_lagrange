-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Monotonicity
public import Elastic.Inputs.Published

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

theorem proper_of_eq_outside {F : Space 3 → Space 3} (h : Continuous F)
    {B : Set (Space 3)} (hb : Bornology.IsBounded B) (he : ∀ x ∉ B, F x = x) :
    IsProperMap F := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨h, fun {K} hk => ?_⟩
  refine (hb.isCompact_closure.union hk).of_isClosed_subset (hk.isClosed.preimage h) ?_
  intro x hx
  by_cases hxb : x ∈ B
  · exact Or.inl (subset_closure hxb)
  · exact Or.inr ((he x hxb) ▸ (show F x ∈ K from hx))

theorem onto_of_volume_formula {F : Space 3 → Space 3} (hf : IsProperMap F)
    {μ : Measure (Space 3)}
    (hvol : ∀ S : Set (Space 3), MeasurableSet S → μ (F ⁻¹' S) = volume S) :
    Function.Surjective F := by
  intro z
  by_contra h
  have ho := hf.isClosedMap.isClosed_range.isOpen_compl
  have hn : volume (range F)ᶜ ≠ 0 := ho.measure_ne_zero volume ⟨z,h⟩
  apply hn
  rw [← hvol _ ho.measurableSet, preimage_compl, preimage_range, compl_univ, measure_empty]

theorem open_pos_of_jac {y : Field 3} (hm : AEMeasurable (volumeJac y) volume)
    (hdet : ∀ᵐ x, 0 < (y.grad x).det) :
    (volume.withDensity (volumeJac y)).IsOpenPosMeasure := by
  have hac := withDensity_absolutelyContinuous' hm
    (hdet.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne')
  exact ⟨fun U hU hne hzero => (hU.measure_ne_zero volume hne) (hac hzero)⟩

end Elastic
