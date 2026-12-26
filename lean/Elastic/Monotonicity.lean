-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- version 0.10 - Connected fibres and connected preimages from the degree formula.
public import Elastic.Definitions

/-!
# Connected preimages, Lemma 2.1(ii)

Let `F : Space 3 → Space 3` be continuous, proper and onto, and let `μ` be a measure that is
positive on nonempty open sets (in the application `μ = det DY dx`). Two facts enter as explicit
hypotheses.

* `hlocal`, the integral degree formula on a bounded open set `V`: for every open ball `B` that
  does not meet `F '' frontier V` there is an integer `d` with `μ (V ∩ F ⁻¹' B) = d |B|`.
* `hglobal`, total degree one: `μ (F ⁻¹' B) = |B|` for measurable `B`.

If a fibre had two separated pieces, then two disjoint bounded open sets would each carry
degree at least one over a small ball, and the total degree would be at least two.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The signed identity `μ (V ∩ F ⁻¹' B) = d |B|` between real numbers gives the identity in
`ℝ≥0∞`, because the measure of a bounded set is finite. The left side is nonnegative, so the
truncation in `ENNReal.ofReal` loses nothing. -/
theorem local_degree_of_signed {F : Space 3 → Space 3} {μ : Measure (Space 3)}
    [IsFiniteMeasureOnCompacts μ]
    (hsigned : ∀ V : Set (Space 3), IsOpen V → Bornology.IsBounded V →
      ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (F '' frontier V) →
        ∃ d : ℤ, (μ (V ∩ F ⁻¹' ball z r)).toReal = (d : ℝ) * (volume (ball z r)).toReal) :
    ∀ V : Set (Space 3), IsOpen V → Bornology.IsBounded V →
      ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (F '' frontier V) →
        ∃ d : ℤ, μ (V ∩ F ⁻¹' ball z r) = ENNReal.ofReal (d : ℝ) * volume (ball z r) := by
  intro V hV hVb z r hr hdisj
  obtain ⟨d, hd⟩ := hsigned V hV hVb z r hr hdisj
  refine ⟨d, ?_⟩
  have hfin : μ (V ∩ F ⁻¹' ball z r) ≠ ⊤ :=
    ((measure_mono (inter_subset_left.trans subset_closure)).trans_lt
      hVb.isCompact_closure.measure_lt_top).ne
  have hball : volume (ball z r) ≠ ⊤ := measure_ball_lt_top.ne
  rw [← ENNReal.ofReal_toReal hfin, hd, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hball]

/-- An integer degree is at least one as soon as the open set over the ball is not empty. -/
theorem volume_ball_le_of_degree {F : Space 3 → Space 3} (hF : Continuous F)
    {μ : Measure (Space 3)} [μ.IsOpenPosMeasure] {V : Set (Space 3)} (hV : IsOpen V)
    {z : Space 3} {r : ℝ} (hne : (V ∩ F ⁻¹' ball z r).Nonempty) {d : ℤ}
    (hd : μ (V ∩ F ⁻¹' ball z r) = ENNReal.ofReal (d : ℝ) * volume (ball z r)) :
    volume (ball z r) ≤ μ (V ∩ F ⁻¹' ball z r) := by
  have hpos : 0 < μ (V ∩ F ⁻¹' ball z r) :=
    (hV.inter (isOpen_ball.preimage hF)).measure_pos μ hne
  have hd0 : 0 < d := by
    by_contra hle
    have hreal : (d : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hle
    rw [hd, ENNReal.ofReal_of_nonpos hreal, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd0
  rw [hd]
  calc volume (ball z r) = 1 * volume (ball z r) := (one_mul _).symm
    _ ≤ ENNReal.ofReal (d : ℝ) * volume (ball z r) := by
      gcongr
      exact ENNReal.one_le_ofReal.mpr hd1

/-- If the preimage of a ball lies in the union of two disjoint open sets, then the ball does not
meet the image of the boundary of the first one. -/
theorem disjoint_ball_image_frontier {F : Space 3 → Space 3} {V₁ V₂ : Set (Space 3)}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hdisj : Disjoint V₁ V₂) {z : Space 3} {r : ℝ}
    (hsub : F ⁻¹' ball z r ⊆ V₁ ∪ V₂) : Disjoint (ball z r) (F '' frontier V₁) := by
  rw [Set.disjoint_left]
  rintro _ hball ⟨x, hx, rfl⟩
  rcases hsub hball with h₁ | h₂
  · exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hV₁) hx h₁
  · exact Set.disjoint_left.mp (hdisj.frontier_left hV₂) hx h₂

/-- For a closed map, a neighbourhood of a fibre contains the preimage of a small ball. -/
theorem exists_ball_preimage_subset {F : Space 3 → Space 3} (hF : IsClosedMap F)
    {V : Set (Space 3)} (hV : IsOpen V) {z : Space 3} (hz : F ⁻¹' {z} ⊆ V) :
    ∃ r : ℝ, 0 < r ∧ F ⁻¹' ball z r ⊆ V := by
  have hopen : IsOpen (F '' Vᶜ)ᶜ := (hF _ hV.isClosed_compl).isOpen_compl
  have hmem : z ∈ (F '' Vᶜ)ᶜ := by
    rintro ⟨x, hx, hxz⟩
    exact hx (hz hxz)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hmem
  refine ⟨r, hr, fun x hx => ?_⟩
  by_contra hxV
  exact hball hx ⟨x, hxV, rfl⟩

/-- Every fibre is connected. -/
theorem isConnected_fibre {F : Space 3 → Space 3} (hF : IsProperMap F)
    (honto : Function.Surjective F) {μ : Measure (Space 3)} [μ.IsOpenPosMeasure]
    (hlocal : ∀ V : Set (Space 3), IsOpen V → Bornology.IsBounded V →
      ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (F '' frontier V) →
        ∃ d : ℤ, μ (V ∩ F ⁻¹' ball z r) = ENNReal.ofReal (d : ℝ) * volume (ball z r))
    (hglobal : ∀ B : Set (Space 3), MeasurableSet B → μ (F ⁻¹' B) = volume B)
    (z : Space 3) : IsConnected (F ⁻¹' {z}) := by
  refine ⟨honto z, isPreconnected_closed_iff.mpr ?_⟩
  intro T₁ T₂ hT₁ hT₂ hcover hne₁ hne₂
  by_contra hempty
  have hK : IsCompact (F ⁻¹' {z}) := hF.isCompact_preimage isCompact_singleton
  have hpieces : Disjoint (F ⁻¹' {z} ∩ T₁) (F ⁻¹' {z} ∩ T₂) := by
    rw [Set.disjoint_left]
    exact fun x hx₁ hx₂ => hempty ⟨x, hx₁.1, hx₁.2, hx₂.2⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK.inter_right hT₁) (hK.inter_right hT₂) hpieces
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Space 3)
  have hV₁ : IsOpen (U₁ ∩ ball 0 R) := hU₁.inter isOpen_ball
  have hV₂ : IsOpen (U₂ ∩ ball 0 R) := hU₂.inter isOpen_ball
  have hb₁ : Bornology.IsBounded (U₁ ∩ ball (0 : Space 3) R) :=
    isBounded_ball.subset inter_subset_right
  have hb₂ : Bornology.IsBounded (U₂ ∩ ball (0 : Space 3) R) :=
    isBounded_ball.subset inter_subset_right
  have hV : Disjoint (U₁ ∩ ball 0 R) (U₂ ∩ ball 0 R) :=
    hU.mono inter_subset_left inter_subset_left
  have hfibre : F ⁻¹' {z} ⊆ (U₁ ∩ ball 0 R) ∪ (U₂ ∩ ball 0 R) := by
    intro x hx
    rcases hcover hx with h₁ | h₂
    · exact Or.inl ⟨hsub₁ ⟨hx, h₁⟩, hR hx⟩
    · exact Or.inr ⟨hsub₂ ⟨hx, h₂⟩, hR hx⟩
  obtain ⟨r, hr, hsub⟩ := exists_ball_preimage_subset hF.isClosedMap (hV₁.union hV₂) hfibre
  have hfr₁ := disjoint_ball_image_frontier hV₁ hV₂ hV hsub
  have hfr₂ := disjoint_ball_image_frontier hV₂ hV₁ hV.symm (by rwa [union_comm])
  obtain ⟨d₁, hd₁⟩ := hlocal _ hV₁ hb₁ z r hr hfr₁
  obtain ⟨d₂, hd₂⟩ := hlocal _ hV₂ hb₂ z r hr hfr₂
  have hmem : ∀ x ∈ F ⁻¹' {z}, x ∈ F ⁻¹' ball z r := by
    intro x hx
    rw [mem_preimage, mem_singleton_iff.mp hx]
    exact mem_ball_self hr
  have hle₁ : volume (ball z r) ≤ μ ((U₁ ∩ ball 0 R) ∩ F ⁻¹' ball z r) := by
    obtain ⟨x, hx, hxT⟩ := hne₁
    exact volume_ball_le_of_degree hF.continuous hV₁
      ⟨x, ⟨hsub₁ ⟨hx, hxT⟩, hR hx⟩, hmem x hx⟩ hd₁
  have hle₂ : volume (ball z r) ≤ μ ((U₂ ∩ ball 0 R) ∩ F ⁻¹' ball z r) := by
    obtain ⟨x, hx, hxT⟩ := hne₂
    exact volume_ball_le_of_degree hF.continuous hV₂
      ⟨x, ⟨hsub₂ ⟨hx, hxT⟩, hR hx⟩, hmem x hx⟩ hd₂
  have htwo : volume (ball z r) + volume (ball z r) ≤ volume (ball z r) :=
    calc volume (ball z r) + volume (ball z r)
        ≤ μ ((U₁ ∩ ball 0 R) ∩ F ⁻¹' ball z r) + μ ((U₂ ∩ ball 0 R) ∩ F ⁻¹' ball z r) :=
          add_le_add hle₁ hle₂
      _ = μ (((U₁ ∩ ball 0 R) ∩ F ⁻¹' ball z r) ∪ ((U₂ ∩ ball 0 R) ∩ F ⁻¹' ball z r)) :=
          (measure_union (hV.mono inter_subset_left inter_subset_left)
            (hV₂.inter (isOpen_ball.preimage hF.continuous)).measurableSet).symm
      _ ≤ μ (F ⁻¹' ball z r) :=
          measure_mono (union_subset inter_subset_right inter_subset_right)
      _ = volume (ball z r) := hglobal _ measurableSet_ball
  have hvol : volume (ball z r) < volume (ball z r) + volume (ball z r) :=
    ENNReal.lt_add_right measure_ball_lt_top.ne (measure_ball_pos volume z hr).ne'
  exact absurd htwo (not_le.mpr hvol)

/-- For a proper map onto the space with connected fibres, the preimage of a nonempty compact
connected set is nonempty, compact and connected. -/
theorem preimage_of_connected_fibres {F : Space 3 → Space 3} (hF : IsProperMap F)
    (honto : Function.Surjective F) (hfib : ∀ z, IsConnected (F ⁻¹' {z}))
    {S : Set (Space 3)} (hS : IsCompact S) (hconn : IsConnected S) :
    (F ⁻¹' S).Nonempty ∧ IsCompact (F ⁻¹' S) ∧ IsConnected (F ⁻¹' S) := by
  have hne : (F ⁻¹' S).Nonempty := hconn.nonempty.preimage honto
  have hK : IsCompact (F ⁻¹' S) := hF.isCompact_preimage hS
  refine ⟨hne, hK, hne, isPreconnected_closed_iff.mpr ?_⟩
  rintro T₁ T₂ hT₁ hT₂ hcover ⟨x₁, hx₁, hxT₁⟩ ⟨x₂, hx₂, hxT₂⟩
  have hclosed₁ : IsClosed (F '' (F ⁻¹' S ∩ T₁)) :=
    hF.isClosedMap _ (hK.inter_right hT₁).isClosed
  have hclosed₂ : IsClosed (F '' (F ⁻¹' S ∩ T₂)) :=
    hF.isClosedMap _ (hK.inter_right hT₂).isClosed
  have himage : S ⊆ F '' (F ⁻¹' S ∩ T₁) ∪ F '' (F ⁻¹' S ∩ T₂) := by
    intro z hz
    obtain ⟨x, rfl⟩ := honto z
    rcases hcover hz with h₁ | h₂
    · exact Or.inl ⟨x, ⟨hz, h₁⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hz, h₂⟩, rfl⟩
  obtain ⟨z, hz, ⟨a, ⟨-, haT⟩, haz⟩, ⟨b, ⟨-, hbT⟩, hbz⟩⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected _ _ hclosed₁ hclosed₂ himage
      ⟨F x₁, hx₁, x₁, ⟨hx₁, hxT₁⟩, rfl⟩ ⟨F x₂, hx₂, x₂, ⟨hx₂, hxT₂⟩, rfl⟩
  have hsub : F ⁻¹' {z} ⊆ F ⁻¹' S := preimage_mono (singleton_subset_iff.mpr hz)
  obtain ⟨x, hx, hxT⟩ :=
    isPreconnected_closed_iff.mp (hfib z).isPreconnected T₁ T₂ hT₁ hT₂ (hsub.trans hcover)
      ⟨a, haz, haT⟩ ⟨b, hbz, hbT⟩
  exact ⟨x, hsub hx, hxT⟩

/-- Lemma 2.1(ii), from the integral degree formula and total degree one. -/
theorem connected_preimage {F : Space 3 → Space 3} (hF : IsProperMap F)
    (honto : Function.Surjective F) {μ : Measure (Space 3)} [μ.IsOpenPosMeasure]
    (hlocal : ∀ V : Set (Space 3), IsOpen V → Bornology.IsBounded V →
      ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (F '' frontier V) →
        ∃ d : ℤ, μ (V ∩ F ⁻¹' ball z r) = ENNReal.ofReal (d : ℝ) * volume (ball z r))
    (hglobal : ∀ B : Set (Space 3), MeasurableSet B → μ (F ⁻¹' B) = volume B)
    {S : Set (Space 3)} (hS : IsCompact S) (hconn : IsConnected S) :
    (F ⁻¹' S).Nonempty ∧ IsCompact (F ⁻¹' S) ∧ IsConnected (F ⁻¹' S) :=
  preimage_of_connected_fibres hF honto (isConnected_fibre hF honto hlocal hglobal) hS hconn

end Elastic
