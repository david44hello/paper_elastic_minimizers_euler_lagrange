-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.ArcLift
public import Elastic.GapGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

def band : Set (Space 3) := cyl 0 ⁻¹' box

def tubeRegion : Set (Space 3) := {x | infDist x coreCircle ≤ 1/4}

/-- Closed parameter rectangle in Proposition 4.1. The integration in Section 6
only uses the interior, called `box`. -/
def closedBand : Set (ℝ × ℝ) := Icc (-(1/16)) (1/16) ×ˢ Icc (4/5) (17/20)

theorem box_sub_closedBand : box ⊆ closedBand :=
  fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,h.2.1.le,h.2.2.le⟩

def angleAbs (x : Space 3) := |Complex.arg ((x 0:ℂ) + (x 1:ℂ) * Complex.I)|

theorem band_inside : band ⊆ tubeRegion := by
  intro x hx
  have hh : cyl 0 x ∈ box := hx
  have hd := infDist_circle_mem (x := x) (t := (cyl 0 x).1) (r := (cyl 0 x).2) rfl
    (abs_le.mpr ⟨hh.1.1.le,hh.1.2.le⟩) ⟨hh.2.1.le,hh.2.2.le⟩
  exact hd.2.trans (by norm_num)

theorem core_inside_tube : coreCircle ⊆ tubeRegion := by
  intro x hx
  change infDist x coreCircle ≤ 1/4
  rw [infDist_zero_of_mem hx]
  norm_num

theorem tube_compact : IsCompact tubeRegion := by
  have hsub : tubeRegion ⊆ thickening 1 coreCircle := fun x hx =>
    (mem_thickening_iff_infDist_lt coreCircle_nonempty).mpr
      ((show infDist x coreCircle ≤ 1/4 from hx).trans_lt (by norm_num))
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le (lipschitz_infDist_pt _).continuous continuous_const,
      (isCompact_coreCircle.isBounded.cthickening).subset
        (hsub.trans (thickening_subset_cthickening _ _))⟩

/-- The constraints on the target of the dent construction used below. -/
def cuts (V : Set (Space 3)) (e : ℝ) : Prop :=
  (∀ z ∈ band, (z ∈ V ↔ angleAbs z < e) ∧ (z ∈ closure V ↔ angleAbs z ≤ e)) ∧
  (∀ z ∈ coreCircle, e ≤ angleAbs z → z ∉ V)

variable {F F₀ g : Space 3 → Space 3} {U V Q : Set (Space 3)} {e t r : ℝ}

/-- The inverse on the tube is single valued, including in the gap. -/
def tubeInverse (F₀ g : Space 3 → Space 3) : Prop :=
  (∀ z ∈ tubeRegion, F₀ (g z) = z) ∧
  ∀ x, F₀ x ∈ tubeRegion → g (F₀ x) = x

theorem gap_outside_points (hbox : (t,r) ∈ box) (he : 0 < e) (he' : e < 1)
    (hcut : cuts V e) (hU : U = F₀ ⁻¹' V) (hout : EqOn F F₀ Uᶜ)
    (hginv : tubeInverse F₀ g) :
    (F ⁻¹' planeArc e t r \ U).Finite ∧
    (∃ q ∈ planeArc e t r, F (g q) = q) := by
  have hr : 0 < r := lt_trans (by norm_num : (0:ℝ) < 4/5) hbox.2.1
  have hb : ∀ z ∈ targetArc t r e, z ∈ band := fun z hz => by
    change cyl 0 z ∈ box
    rw [hz.1]
    exact hbox
  have hends := targetArc_ends hr he.le he' t
  constructor
  · refine ((finite_singleton (negativeEndpoint t r e)).insert
      (positiveEndpoint t r e) |>.image g).subset ?_
    rintro x ⟨hx,hxc⟩
    have hz : F₀ x ∈ targetArc t r e := by rw [← hout hxc]; exact hx
    have hxb := hb _ hz
    have hn : F₀ x ∉ V := by simpa only [hU,mem_preimage] using hxc
    have ha : angleAbs (F₀ x) = e :=
      le_antisymm hz.2 (le_of_not_gt fun h => hn ((hcut.1 _ hxb).1.mpr h))
    exact ⟨F₀ x,by rw [← hends]; exact ⟨hz,ha⟩,hginv.2 x (band_inside hxb)⟩
  · let q := positiveEndpoint t r e
    have hq : q ∈ targetArc t r e := positiveEndpoint_mem hr he.le he' t
    have hangle : angleAbs q = e := by
      have hx : q ∈ ({positiveEndpoint t r e,negativeEndpoint t r e} : Set (Space 3)) :=
        Or.inl rfl
      rw [← hends] at hx
      exact hx.2
    have hq' := hginv.1 q (band_inside (hb _ hq))
    have hn : g q ∉ U := by
      rw [hU, mem_preimage, hq', (hcut.1 _ (hb _ hq)).1, hangle]
      exact lt_irrefl _
    exact ⟨q,hq,(hout hn).trans hq'⟩

theorem missing_arc_inverse (hbox : (t,r) ∈ box)
    (hcut : cuts V e) (hout : EqOn F F₀ Uᶜ)
    (hginv : tubeInverse F₀ g) (himg : MapsTo F U (closure V)) :
    ∀ z, cyl 0 z = (t,r) → z ∉ gapRegion e → ∀ x, F x = z → x = g z := by
  intro z hz hn x hx
  have hb : z ∈ band := by
    change cyl 0 z ∈ box
    rw [hz]
    exact hbox
  have hxc : x ∉ U := fun hu => hn ((hcut.1 _ hb).2.mp (hx ▸ himg hu))
  have heq : F₀ x = z := (hout hxc).symm.trans hx
  exact (hginv.2 x (by rw [heq]; exact band_inside hb)).symm.trans (congrArg g heq)

theorem near_knot {κ : ℝ} (he : 0 < e) (he' : e < 1)
    (hcut : cuts V e) (hU : U = F₀ ⁻¹' V) (hout : EqOn F F₀ Uᶜ)
    (hginv : tubeInverse F₀ g) (hgQ : MapsTo g coreCircle Q)
    (hg : ∀ x ∈ coreCircle, ∀ y ∈ coreCircle, dist x y ≤ 2*e → dist (g x) (g y) ≤ κ/4) :
    ∀ k ∈ g '' coreCircle, ∃ w ∈ Q, dist k w ≤ κ/4 ∧ ‖proj (F w)‖ = 1 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,hya,hd⟩ := core_near_kept he.le he' hx
  have hgy := hginv.1 y (core_inside_tube hy)
  have hn : g y ∉ U := by
    rw [hU, mem_preimage, hgy]
    exact hcut.2 y hy hya
  refine ⟨g y,hgQ hy,hg x hx y hy hd,?_⟩
  rw [hout hn,hgy,← dist_zero_right]
  exact congrArg Prod.snd (show cyl 0 y = (0,1) from hy)

end Elastic
