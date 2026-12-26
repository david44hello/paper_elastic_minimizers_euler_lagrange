-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Dent

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- The non-filling conclusion needed from the reference map of
Proposition 4.1 on the prescribed band of longitudes. -/
def longitudeCondition (g : Space 3 → Space 3) : Prop :=
  ∀ t r, (t,r) ∈ box →
    ¬ ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall 0 r) ∧
      (∀ x ∈ closedBall (0:Space 2) r, σ x ∉ g '' coreCircle) ∧
      EqOn σ (g ∘ horizontal t) (sphere 0 r)

def discsInside (Q : Set (Space 3)) : Prop :=
  ∀ t r, (t,r) ∈ box → ∀ v ∈ closedBall (0:Space 2) r, horizontal t v ∈ Q

def closedLongitude (g : Space 3 → Space 3) : Prop :=
  ∀ t r, (t,r) ∈ closedBand →
    ¬ ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall 0 r) ∧
      (∀ x ∈ closedBall (0:Space 2) r, σ x ∉ g '' coreCircle) ∧
      EqOn σ (g ∘ horizontal t) (sphere 0 r)

variable {y : Field 3} {F F₀ g : Space 3 → Space 3} {U V Q : Set (Space 3)}
    {e t r δ η κ : ℝ}

theorem disc_obstruction (hbox : (t,r) ∈ box)
    (he : 0 < e) (he' : e < 1) (heη : e ≤ η)
    (hδ : 0 < δ) (hδκ : 12*δ ≤ 3*κ/4) (hη : η ≤ 1/20)
    (hcut : cuts V e) (hU : U = F₀ ⁻¹' V) (hout : EqOn F F₀ Uᶜ)
    (hginv : tubeInverse F₀ g) (hgQ : MapsTo g coreCircle Q)
    (hg : ContinuousOn g tubeRegion) (hloop : longitudeCondition g)
    (hcore : ∀ x ∈ coreCircle, ∀ y ∈ coreCircle, dist x y ≤ 2*e → dist (g x) (g y) ≤ κ/4)
    (hgmod : ∀ x ∈ tubeRegion, ∀ y ∈ tubeRegion, dist x y ≤ 2*η → dist (g x) (g y) ≤ δ/2)
    (hmod : ∀ x ∈ Q, ∀ w ∈ Q, dist x w < κ → dist (F x) (F w) < 3/20)
    (himg : MapsTo F U (closure V)) (hfix : ∀ x ∉ Q, F x = x) (hd : discsInside Q)
    (honto : Function.Surjective F)
    (hconn : ∀ S, IsCompact S → IsConnected S → IsConnected (F ⁻¹' S))
    (hey : EqOn F y.val U)
    (hshort : circleMeasure y (gapSource e y U) 0 t r univ < ENNReal.ofReal (δ/2)) :
    obstructed F Q (g '' coreCircle) δ η t := by
  have hr : 0 < r := lt_trans (by norm_num : (0:ℝ) < 4/5) hbox.2.1
  have hr1 : r ≤ 17/20 := hbox.2.2.le
  have hh : ∀ v ∈ sphere (0:Space 2) r, horizontal t v ∈ tubeRegion := by
    intro v hv
    apply band_inside
    change cyl 0 (horizontal t v) ∈ box
    rw [horizontal_cyl, mem_sphere_zero_iff_norm.mp hv]
    exact hbox
  have hne := near_knot he he' hcut hU hout hginv hgQ hcore
  have hfar := knot_separation hmod hne hr1 hδκ t
  have hpre : ∀ v ∈ closedBall (0:Space 2) r, ∀ x, F x = horizontal t v → x ∈ Q := by
    intro v hv x hx
    by_contra hn
    rw [hfix x hn] at hx
    exact hn (hx.symm ▸ hd t r hbox v hv)
  have hsmall : η < r/10 := by linarith [hbox.2.1]
  refine ⟨r,hbox,hr,hsmall,fun v _ => honto _,fun v hv x hx =>
    ⟨hpre v hv x hx,hfar v hv x (hpre v hv x hx) hx⟩,g ∘ horizontal t,
    hg.comp (horizontal_isometry t).continuous.continuousOn hh,?_,?_,hloop t r hbox⟩
  · obtain ⟨hfin, hanchor⟩ := gap_outside_points hbox he he' hcut hU hout hginv
    have hcon := hconn _ (isCompact_targetArc hr he' t) (isConnected_targetArc hr he.le he' t)
    refine near_boundary_lift hey hδ hcon hfin hanchor ?_
      (missing_arc_inverse hbox hcut hout hginv himg) hshort
    intro a ha b hb
    have hh' : ∀ z ∈ planeArc e t r, z ∈ tubeRegion := by
      intro z hz
      apply band_inside
      change cyl 0 z ∈ box
      rw [show cyl 0 z = (t,r) from hz.1]
      exact hbox
    exact hgmod a (hh' a ha) b (hh' b hb)
      ((dist_le_of_mem_targetArc hr (by linarith) he' (t := t) ha hb).trans (by linarith))
  · intro v hv u hu hdist
    have hclose : dist (horizontal t v) (horizontal t u) ≤ 2*η := by
      rw [(horizontal_isometry t).dist_eq, dist_comm]
      exact hdist
    exact (hgmod _ (hh _ hv) _ (hh _ hu) hclose).trans (by linarith)

end Elastic
