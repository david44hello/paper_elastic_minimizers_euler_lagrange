-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.HexFibre
public import Elastic.Scale

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace Elastic.Equianharmonic.FlatChart
open InsideOut
open Trefoil (phase scale)

def inner (A : FlatChart) := ‖A.v‖/2
def width (A : FlatChart) := A.inner * baseScale A.c A.d
def threshold (A : FlatChart) (η : ℝ) := (η * A.width)^6

variable (A : FlatChart)

theorem inner_pos : 0 < A.inner := half_pos (norm_pos_iff.mpr A.shortest.2.1)
theorem width_pos : 0 < A.width := mul_pos A.inner_pos (baseScale_pos A.norm)
theorem threshold_pos {η : ℝ} (hη : 0 < η) : 0 < A.threshold η :=
  pow_pos (mul_pos hη A.width_pos) _

/-- The cut remains in the region of exact polar coordinates, with a
second circle left over for a collar. -/
structure Cut (A : FlatChart) (η : ℝ) : Prop where
  pos : 0 < η
  small : η < 1/4
  tube : A.threshold (2*η) < Trefoil.tubeRadius
  collar : ∀ z ∈ cell, z ≠ 0 → ‖z‖ ≤ 2*η*A.inner →
    A.height z = (‖z‖ * baseScale A.c A.d)^6 ∧
      z * phase (A.point z) = (‖z‖ : ℂ) * basePhase A.c A.d
  away : ∀ z ∈ cell, 2*η*A.inner < ‖z‖ → A.threshold (2*η) < A.height z

theorem exists_cut : ∃ η, Cut A η := by
  obtain ⟨δ,hδ,he⟩ := A.near_zero
  obtain ⟨m,hm,hg⟩ := A.far_min hδ
  have h₁ : ∀ᶠ η : ℝ in 𝓝 0, 2*η*A.inner < δ :=
    (show Continuous (fun η : ℝ => 2*η*A.inner) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  have h₂ : ∀ᶠ η : ℝ in 𝓝 0, A.threshold (2*η) < min m Trefoil.tubeRadius :=
    (show Continuous (fun η : ℝ => A.threshold (2*η)) by unfold threshold; fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [threshold] using lt_min hm Trefoil.tubeRadius_pos))
  obtain ⟨η, ⟨ha,hb,hc⟩, (hd : 0 < η)⟩ :=
    (((h₁.and (h₂.and (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨η,hd,hc,(lt_min_iff.mp hb).2,fun z hz hn h => he z hz hn (h.trans_lt ha),?_⟩
  intro z hz h
  rcases lt_or_ge ‖z‖ δ with hl|hl
  · have hpos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hd) A.inner_pos
    rw [(he z hz (norm_pos_iff.mp (hpos.trans h)) hl).1,threshold,width,← mul_assoc]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right h (baseScale_pos A.norm))
      (mul_pos hpos (baseScale_pos A.norm)).le (by decide)
  · exact (lt_min_iff.mp hb).1.trans_le (hg _ hz hl)

namespace Cut
variable {A : FlatChart} {η : ℝ} (h : Cut A η) {z : ℂ}
include h

theorem le_height_iff (hz : z ∈ cell) (hne : z ≠ 0) :
    A.threshold η ≤ A.height z ↔ η*A.inner ≤ ‖z‖ := by
  have hp := h.pos
  have hw := A.width_pos
  rcases le_or_gt ‖z‖ (2*η*A.inner) with hl|hl
  · have hb := baseScale_pos A.norm
    rw [(h.collar _ hz hne hl).1, threshold, width, ← mul_assoc,
      pow_le_pow_iff_left₀ (mul_pos (mul_pos hp A.inner_pos) hb).le
        (mul_nonneg (norm_nonneg _) hb.le) (by decide : 6 ≠ 0)]
    exact mul_le_mul_iff_left₀ hb
  · have he : η ≤ 2*η := by linarith
    have he' : A.threshold η ≤ A.threshold (2*η) :=
      pow_le_pow_left₀ (mul_pos hp hw).le (mul_le_mul_of_nonneg_right he hw.le) _
    exact iff_of_true (he'.trans (h.away _ hz hl).le)
      ((mul_le_mul_of_nonneg_right he A.inner_pos.le).trans hl.le)

theorem ne_zero (hz : z ∈ annulus (hexRadius A.v) (η*A.inner)) : z ≠ 0 :=
  norm_pos_iff.mp ((mul_pos h.pos A.inner_pos).trans_le hz.1)

theorem param_mem (hz : z ∈ annulus (hexRadius A.v) (η*A.inner)) :
    A.param z ∈ Trefoil.curve (Ici (A.threshold η)) := by
  have hc := (A.mem_cell z).mpr hz.2
  exact ⟨A.param_eq_one hc (h.ne_zero hz),(h.le_height_iff hc (h.ne_zero hz)).mpr hz.1⟩

def q (h : Cut A η) (z : annulus (hexRadius A.v) (η*A.inner)) :
    Trefoil.fibre (Ici (A.threshold η)) :=
  (Trefoil.radialHomeo _).symm ⟨A.param z,h.param_mem z.2⟩

theorem isGluing : IsGluing (hexRadius A.v) (η*A.inner) (A.threshold η) h.q where
  continuous := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun z =>
      (A.point_smooth ((A.mem_cell _).mpr z.2.2) (h.ne_zero z.2)).continuousAt.comp
        continuousAt_subtypeVal
  surjective y := by
    let x := Trefoil.radialHomeo _ y
    obtain ⟨z,hz,hn,he⟩ := A.cell_onto x.2.1
    have hle : A.threshold η ≤ A.height z := by
      rw [height,he]
      exact x.2.2
    have ha : z ∈ annulus (hexRadius A.v) (η*A.inner) :=
      ⟨(h.le_height_iff hz hn).mp hle,(A.mem_cell z).mp hz⟩
    refine ⟨⟨z,ha⟩,?_⟩
    apply (Trefoil.radialHomeo _).injective
    rw [q,Homeomorph.apply_symm_apply]
    exact Subtype.ext he
  map_rotate z w he := by
    change A.point w = Trefoil.monodromy (A.point z)
    rw [he]
    exact A.point_rotation ((A.mem_cell _).mpr z.2.2) (h.ne_zero z.2)
  eq_or_edge z w he := by
    have he' := (Trefoil.radialHomeo _).symm.injective he
    exact (A.eq_or_edge ((A.mem_cell _).mpr z.2.2) (h.ne_zero z.2)
      ((A.mem_cell _).mpr w.2.2) (h.ne_zero w.2) (congrArg Subtype.val he')).imp_left Subtype.ext

end Cut
end Elastic.Equianharmonic.FlatChart
