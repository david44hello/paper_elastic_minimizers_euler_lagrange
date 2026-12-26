-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.SphereCoords

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic
namespace ConnectedTarget
open SphereCoords

/-- The coordinates (z, w) with z on the unit circle, with one point removed. -/
def punctured (q : Pair) : Set Pair := {x | ‖x.1‖ = 1 ∧ x ≠ q}

/-- The part of the unit sphere with nonzero first component, with one point removed. -/
def regular (p : Pair) : Set Pair := {y | y ∈ Trefoil.threeSphere ∧ y.1 ≠ 0 ∧ y ≠ p}

theorem rank_complex : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  exact Cardinal.one_lt_two

/-- The product of the circle and the punctured plane is connected and dense in the
punctured cylinder, so the latter is connected. -/
theorem punctured_connected (q : Pair) : IsPreconnected (punctured q) := by
  have hc : IsPreconnected (sphere (0:ℂ) 1 ×ˢ ({q.2}ᶜ : Set ℂ)) :=
    (isPreconnected_sphere rank_complex 0 1).prod
      (isConnected_compl_singleton_of_one_lt_rank rank_complex q.2).isPreconnected
  refine hc.subset_closure ?_ ?_
  · rintro ⟨z, w⟩ ⟨hz, hw⟩
    exact ⟨mem_sphere_zero_iff_norm.mp hz, fun h => hw (congrArg Prod.snd h)⟩
  · rintro ⟨z, w⟩ ⟨hz, -⟩
    rw [closure_prod_eq, isClosed_sphere.closure_eq, (dense_compl_singleton q.2).closure_eq]
    exact ⟨mem_sphere_zero_iff_norm.mpr hz, mem_univ _⟩

theorem fst_ne {x : Pair} (hx : ‖x.1‖ = 1) : x.1 ≠ 0 :=
  norm_ne_zero_iff.mp (hx ▸ one_ne_zero)

theorem ne_zero {x : Pair} (hx : ‖x.1‖ = 1) : x ≠ 0 :=
  fun h => fst_ne hx (congrArg Prod.fst h)

/-- On the cylinder, the map x ↦ (dir x.1, normal x) recovers the coordinates of unit x. -/
theorem coords_unit {x : Pair} (hx : ‖x.1‖ = 1) : (dir (unit x).1, normal (unit x)) = x := by
  rw [dir_unit_fst (ne_zero hx), normal_unit (ne_zero hx), dir_of_unit hx, normal, hx,
    Complex.ofReal_one, div_one]

theorem image_unit {p : Pair} (hp : p ∈ Trefoil.threeSphere) (h1 : p.1 ≠ 0) :
    unit '' punctured (dir p.1, normal p) = regular p := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
    refine ⟨unit_mem (ne_zero hx), unit_fst_ne (fst_ne hx), fun h => hne ?_⟩
    rw [← coords_unit hx, h]
  · rintro ⟨hy, hy1, hne⟩
    refine ⟨(dir y.1, normal y), ⟨dir_norm hy1, fun h => hne ?_⟩, normal_form hy hy1⟩
    rw [← normal_form hy hy1, h, normal_form hp h1]

/-- The regular part of the target sphere stays connected after one point is removed. -/
theorem regular_connected {p : Pair} (hp : p ∈ Trefoil.threeSphere) (h1 : p.1 ≠ 0) :
    IsPreconnected (regular p) := by
  rw [← image_unit hp h1]
  exact (punctured_connected _).image _ fun x hx =>
    (unit_smooth (ne_zero hx.1)).continuousAt.continuousWithinAt

end ConnectedTarget

theorem connected_target (p : SphereCoords.Pair) (hp : p ∈ Trefoil.threeSphere) (h1 : p.1 ≠ 0) :
    IsPreconnected {y : SphereCoords.Pair | y ∈ Trefoil.threeSphere ∧ y.1 ≠ 0 ∧ y ≠ p} :=
  ConnectedTarget.regular_connected hp h1

end Elastic
