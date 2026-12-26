-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Divergence

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- If a nonnegative height integral is dominated on every Borel set
by a finite measure, its density gives an almost everywhere bound.
The singular part of the dominating measure may be discarded. -/
theorem height_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume)
    (h : ∀ S : Set ℝ, MeasurableSet S → (∫⁻ t in S, f t) ≤ μ S) :
    f ≤ᵐ[volume] μ.rnDeriv volume := by
  obtain ⟨N,hm,hμ,hv⟩ := μ.mutuallySingular_singularPart volume
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hf ?_
  intro S hS _
  have he : S =ᵐ[volume] S ∩ N := by
    have hN : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ N := ae_iff.mpr hv
    filter_upwards [hN] with t ht
    simp [ht]
  rw [Measure.restrict_congr_set he]
  refine (h _ (hS.inter hm)).trans ?_
  have hh := congrArg (fun m : Measure ℝ => m (S ∩ N))
    (μ.haveLebesgueDecomposition_add volume)
  rw [add_apply, measure_mono_null inter_subset_right hμ,
    zero_add, withDensity_apply _ (hS.inter hm)] at hh
  exact hh.le

/-- Choose one height in the positive-measure set at which both budgets
and the regularity property hold for every centre in a countable family. -/
theorem choose_height {T : Set ℝ} (hT : volume T ≠ 0)
    {A B : ℕ → ℝ → ℝ≥0∞} {P : ℕ → ℝ → Prop}
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hA : ∀ i, AEMeasurable (A i) volume) (hB : ∀ i, AEMeasurable (B i) volume)
    (hα : ∀ i, ∀ S : Set ℝ, MeasurableSet S → (∫⁻ t in S, A i t) ≤ μ S)
    (hβ : ∀ i, ∀ S : Set ℝ, MeasurableSet S → (∫⁻ t in S, B i t) ≤ ν S)
    (hP : ∀ i, ∀ᵐ t, P i t) :
    ∃ t ∈ T, ∃ a b : ℝ≥0∞, a ≠ ∞ ∧ b ≠ ∞ ∧
      ∀ i, A i t ≤ a ∧ B i t ≤ b ∧ P i t := by
  have hgood : ∀ᵐ t, ∀ i, A i t ≤ μ.rnDeriv volume t ∧
      B i t ≤ ν.rnDeriv volume t ∧ P i t := by
    exact ae_all_iff.mpr fun i =>
      (height_bound (hA i) (hα i)).and ((height_bound (hB i) (hβ i)).and (hP i))
  have hfull := (μ.rnDeriv_lt_top volume).and ((ν.rnDeriv_lt_top volume).and hgood)
  by_contra! hnone
  apply hT
  refine measure_mono_null ?_ (ae_iff.mp hfull)
  intro t ht ht'
  have hbad := hnone t ht _ _ ht'.1.ne ht'.2.1.ne
  obtain ⟨i, hi⟩ := hbad
  exact hi (ht'.2.2 i).1 (ht'.2.2 i).2.1 (ht'.2.2 i).2.2

theorem approximate_centre {Z : Type*} [MetricSpace Z] {z : ℕ → Z}
    (hd : DenseRange z) (p : Z) :
    ∃ i : ℕ → ℕ, Tendsto (fun j => dist (z (i j)) p) atTop (𝓝 0) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hd p)
  choose i hi using hu
  refine ⟨i, ?_⟩
  simpa only [hi, dist_self] using hlim.dist (tendsto_const_nhds (x := p))

/-- A family of radial densities with a common finite dominating measure
on heights. This is the conclusion required from the coarea estimates. -/
def controlled (A : ℕ → ℝ → ℝ → ℝ≥0∞) : Prop :=
  ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    (∀ i, AEMeasurable (fun t => ∫⁻ r in Ioi 0, A i t r) volume) ∧
    (∀ i, ∀ S : Set ℝ, MeasurableSet S →
      (∫⁻ t in S, ∫⁻ r in Ioi 0, A i t r) ≤ μ S) ∧
    (∀ i, ∀ᵐ t, AEMeasurable (A i t) (volume.restrict (Ioi 0)))

/-- A pinch point on each height in T is incompatible with two
controlled families satisfying the critical radial inequality. No
measurable choice of pinch points or centres is needed. -/
theorem pinch_contradiction {Z : Type*} [MetricSpace Z] {z : ℕ → Z}
    (hd : DenseRange z) {T : Set ℝ} (hT : volume T ≠ 0)
    {c m ν : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (hν : 0 ≤ ν) (hk : 1 ≤ m / (1 + ν))
    {L C : ℝ≥0∞} (hL : L ≠ 0) (hL' : L ≠ ∞) (hC : C ≠ ∞)
    {A B : ℕ → ℝ → ℝ → ℝ≥0∞} (hA : controlled A) (hB : controlled B)
    {long : ℕ → ℝ → ℝ → Prop}
    (hpinch : ∀ t ∈ T, ∃ p : Z, ∀ i, ∀ r ∈ Ioo (dist (z i) p) c, long i t r)
    (hineq : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), long i t r →
      L ≤ B i t r * (C * ENNReal.ofReal r) ^ m * A i t r ^ ν) : False := by
  obtain ⟨μ, hμ, ha, hα, hma⟩ := hA
  obtain ⟨ξ, hξ, hb, hβ, hmb⟩ := hB
  obtain ⟨t, ht, a, b, hat, hbt, hall⟩ := choose_height hT μ ξ ha hb hα hβ
    (fun i => (hma i).and ((hmb i).and (hineq i)))
  obtain ⟨p, hp⟩ := hpinch t ht
  obtain ⟨i, hi⟩ := approximate_centre hd p
  refine slice_contradiction (u := 1) hc hi (fun _ => dist_nonneg) hm hν
    (by simpa using hk) hL hL' hC hat hbt ?_
  intro j
  obtain ⟨ha', hb', hma', hmb', hest⟩ := hall (i j)
  have hs : Ioo (dist (z (i j)) p) c ⊆ Ioi 0 := fun _ hr => dist_nonneg.trans_lt hr.1
  have hm' := Measure.restrict_mono hs (le_refl (volume : Measure ℝ))
  refine ⟨A (i j) t, B (i j) t, hma'.mono_measure hm', hmb'.mono_measure hm',
    (lintegral_mono_set hs).trans ha', (lintegral_mono_set hs).trans hb', ?_⟩
  filter_upwards [ae_mono hm' hest, ae_restrict_mem measurableSet_Ioo] with r hr hr'
  rw [ENNReal.rpow_one]
  exact hr (hp (i j) r hr')

end Elastic
