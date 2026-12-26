-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- version 0.10 - Almost everywhere uniqueness of preimages and volumes of images.
public import Elastic.Definitions
public import Elastic.Family

/-!
# Lemma 2.1(i): multiplicity one and volumes of images

Let `Y` be a continuous field of class `W^{1,p}_loc` with `p > 3` and `det DY > 0` a.e., equal
to the identity outside a compact set, and let `N(Y,E,z)` be the number of points of `E` that
`Y` maps to `z`. Two published theorems enter as hypotheses.

* `Published.areaSpace`, the area formula `∫_E |det DY| dx = ∫ N(Y,E,z) dz` for Borel `E`.
* `Published.degreeSpace`, of which only `∫_{Y⁻¹(S)} det DY dx = |S|` for Borel `S` is used.

The area formula on `Y⁻¹(S)` gives `∫_S N(Y,ℝ³,z) dz = |S|` for every Borel `S`, so
`N(Y,ℝ³,·) = 1` almost everywhere. Where this holds, `N(Y,E,·)` is the indicator function of
`Y(E)`, and the area formula on `E` becomes `∫_E det DY dx = |Y(E)|`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The number of points of `E` that are mapped to `z`, with values in `[0,∞]`. -/
def multiplicity (Y : Field 3) (E : Set (Space 3)) (z : Space 3) : ℝ≥0∞ :=
  ENat.toENNReal (E ∩ Y.val ⁻¹' {z}).encard

/-- The area formula of Marcus and Mizel, and of Malý, Swanson and Ziemer, for the continuous
representative of a Sobolev map with exponent larger than the dimension: for Borel `E` the
multiplicity function is Lebesgue measurable and `∫_E |det DY| dx = ∫ N(Y,E,z) dz`. -/
def Published.areaSpace : Prop :=
  ∀ p : ℝ, 3 < p → ∀ Y, globalField p Y →
    ∀ E : Set (Space 3), MeasurableSet E →
      AEMeasurable (multiplicity Y E) volume ∧
        (∫⁻ x in E, ENNReal.ofReal |(Y.grad x).det|) = ∫⁻ z, multiplicity Y E z

variable {p : ℝ} {Y : Field 3} {E S Q : Set (Space 3)} {z : Space 3}

theorem multiplicity_eq_one_iff :
    multiplicity Y E z = 1 ↔ ∃! x, x ∈ E ∧ Y.val x = z := by
  rw [multiplicity, ← ENat.toENNReal_one, ENat.toENNReal_inj, encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    have hmem : ∀ w, (w ∈ E ∧ Y.val w = z) ↔ w = x := fun w => by
      simpa using Set.ext_iff.mp hx w
    exact ⟨x, (hmem x).mpr rfl, fun w hw => (hmem w).mp hw⟩
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, Set.ext fun w => ⟨fun hw => huniq w hw, fun hw => ?_⟩⟩
    rw [mem_singleton_iff.mp hw]
    exact hx

theorem multiplicity_eq_zero_iff : multiplicity Y E z = 0 ↔ z ∉ Y.val '' E := by
  rw [multiplicity, ← ENat.toENNReal_zero, ENat.toENNReal_inj, encard_eq_zero,
    eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨x, hx, hxz⟩ => h x ⟨hx, hxz⟩, fun h x hx => h ⟨x, hx.1, hx.2⟩⟩

/-- Points outside `S` have no preimage in `Y⁻¹(S)`, and points of `S` have all of theirs. -/
theorem multiplicity_preimage (Y : Field 3) (S : Set (Space 3)) :
    multiplicity Y (Y.val ⁻¹' S) = S.indicator (multiplicity Y univ) := by
  funext z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz, multiplicity, multiplicity, univ_inter,
      inter_eq_self_of_subset_right (preimage_mono (singleton_subset_iff.mpr hz))]
  · rw [indicator_of_notMem hz, multiplicity_eq_zero_iff]
    rintro ⟨x, hx, rfl⟩
    exact hz hx

/-- Over a point with exactly one preimage the multiplicity on `E` is `0` or `1`. -/
theorem multiplicity_eq_indicator (h : multiplicity Y univ z = 1) (E : Set (Space 3)) :
    multiplicity Y E z = (Y.val '' E).indicator 1 z := by
  by_cases hz : z ∈ Y.val '' E
  · rw [indicator_of_mem hz, Pi.one_apply, multiplicity_eq_one_iff]
    obtain ⟨x, hx, hxz⟩ := hz
    exact ⟨x, ⟨hx, hxz⟩, fun w hw =>
      (multiplicity_eq_one_iff.mp h).unique ⟨mem_univ w, hw.2⟩ ⟨mem_univ x, hxz⟩⟩
  · rw [indicator_of_notMem hz, multiplicity_eq_zero_iff]
    exact hz

/-- The determinant is positive almost everywhere, so the area formula holds without the
absolute value. -/
theorem area_volumeJac (area : Published.areaSpace) (hp : 3 < p) (hY : globalField p Y)
    (hE : MeasurableSet E) :
    (∫⁻ x in E, volumeJac Y x) = ∫⁻ z, multiplicity Y E z := by
  rw [← (area p hp Y hY E hE).2]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hY.2.2.2.2] with x hx
  rw [volumeJac, abs_of_pos hx]

/-- Almost every point has multiplicity one. -/
theorem multiplicity_ae_one (area : Published.areaSpace) (degree : Published.degreeSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x) :
    ∀ᵐ z, multiplicity Y univ z = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (area p hp Y hY univ MeasurableSet.univ).1 aemeasurable_const (g := fun _ => 1) ?_
  intro S hS _
  have hpre : MeasurableSet (Y.val ⁻¹' S) := hY.1.measurable hS
  rw [setLIntegral_one, ← (degree p hp Y hY Q hQ hfix).1 S hS, withDensity_apply _ hpre,
    area_volumeJac area hp hY hpre, multiplicity_preimage, lintegral_indicator hS]

/-- Lemma 2.1(i), first half: almost every point has exactly one preimage. -/
theorem ae_existsUnique_preimage (area : Published.areaSpace) (degree : Published.degreeSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x) :
    ∀ᵐ z, ∃! x, Y.val x = z := by
  filter_upwards [multiplicity_ae_one area degree hp hY hQ hfix] with z hz
  simpa using multiplicity_eq_one_iff.mp hz

/-- Lemma 2.1(i), second half, for Borel sets: the image is Lebesgue measurable and its volume
is the integral of the determinant. -/
theorem image_volume_borel (area : Published.areaSpace) (degree : Published.degreeSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x)
    (hE : MeasurableSet E) :
    NullMeasurableSet (Y.val '' E) volume ∧
      volume (Y.val '' E) = ∫⁻ x in E, volumeJac Y x := by
  have hind : multiplicity Y E =ᵐ[volume] (Y.val '' E).indicator 1 := by
    filter_upwards [multiplicity_ae_one area degree hp hY hQ hfix] with z hz
    exact multiplicity_eq_indicator hz E
  have hnull : NullMeasurableSet (Y.val '' E) volume :=
    (aemeasurable_indicator_const_iff (1 : ℝ≥0∞)).mp
      ((area p hp Y hY E hE).1.congr hind)
  refine ⟨hnull, ?_⟩
  rw [area_volumeJac area hp hY hE, lintegral_congr_ae hind, lintegral_indicator_one₀ hnull]

/-- Lusin's property (N), a consequence of the area formula. -/
theorem image_null (area : Published.areaSpace) (hp : 3 < p) (hY : globalField p Y)
    (hE : volume E = 0) : volume (Y.val '' E) = 0 := by
  obtain ⟨T, hET, hT, hT0⟩ := exists_measurable_superset_of_null hE
  have hzero : (∫⁻ z, multiplicity Y T z) = 0 := by
    rw [← area_volumeJac area hp hY hT, Measure.restrict_eq_zero.mpr hT0, lintegral_zero_measure]
  have hae := (lintegral_eq_zero_iff' (area p hp Y hY T hT).1).mp hzero
  refine measure_mono_null (image_mono hET) (measure_eq_zero_iff_ae_notMem.mpr ?_)
  filter_upwards [hae] with z hz
  exact multiplicity_eq_zero_iff.mp hz

/-- Lemma 2.1(i), second half, for Lebesgue measurable sets. -/
theorem image_volume (area : Published.areaSpace) (degree : Published.degreeSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x)
    (hE : NullMeasurableSet E volume) :
    NullMeasurableSet (Y.val '' E) volume ∧
      volume (Y.val '' E) = ∫⁻ x in E, volumeJac Y x := by
  obtain ⟨T, hTE, hT, hae⟩ := hE.exists_measurable_subset_ae_eq
  obtain ⟨hnull, hvol⟩ := image_volume_borel area degree hp hY hQ hfix hT
  have hrest : volume (Y.val '' (E \ T)) = 0 :=
    image_null area hp hY (ae_subset.mp (hae.mem_iff.mono fun _ hx => hx.mpr))
  have himage : (Y.val '' E : Set (Space 3)) =ᵐ[volume] Y.val '' T := by
    rw [← union_sdiff_cancel hTE, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hrest)
  exact ⟨hnull.congr himage.symm,
    (measure_congr himage).trans (hvol.trans (setLIntegral_congr hae))⟩

/-- Lemma 2.1(i). -/
theorem lemma_monotone_i (area : Published.areaSpace) (degree : Published.degreeSpace)
    (hp : 3 < p) (hY : globalField p Y) (hQ : IsCompact Q) (hfix : ∀ x ∉ Q, Y.val x = x) :
    (∀ᵐ z, ∃! x, Y.val x = z) ∧
      ∀ E : Set (Space 3), NullMeasurableSet E volume →
        NullMeasurableSet (Y.val '' E) volume ∧
          (∫⁻ x in E, volumeJac Y x) = volume (Y.val '' E) :=
  ⟨ae_existsUnique_preimage area degree hp hY hQ hfix, fun _ hE =>
    ⟨(image_volume area degree hp hY hQ hfix hE).1,
      (image_volume area degree hp hY hQ hfix hE).2.symm⟩⟩

end Elastic
