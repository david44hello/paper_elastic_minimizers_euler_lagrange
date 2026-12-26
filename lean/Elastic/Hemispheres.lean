-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Stereo
public import Elastic.Coordinates

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius ContDiff

namespace Elastic
namespace Stereo
open Trefoil SphereCoords

/-! ### The two hemispheres of the unit sphere of `ℂ²`

The hemispheres `{Im v ≤ 0}` and `{0 ≤ Im v}` are the images of the closed unit ball of `ℝ³`
under two smooth parametrizations of open subsets of the sphere. Each closed hemisphere is the
closure of the complement of the other one. -/

/-- The inverse stereographic projection. It maps the unit ball to `{Im v < 0}`. -/
def south : Space 3 → Pair := lift3

/-- The antipodal parametrization. It maps the unit ball to `{0 < Im v}`. -/
def north (z : Space 3) : Pair := -lift3 z

variable {x : Pair} {z : Space 3}

theorem north_eq : north = Neg.neg ∘ south := rfl

theorem neg_mem_sphere : -x ∈ threeSphere ↔ x ∈ threeSphere := by
  simp [threeSphere]

theorem south_mem (z : Space 3) : south z ∈ threeSphere := lift3_mem z

theorem north_mem (z : Space 3) : north z ∈ threeSphere := neg_mem_sphere.mpr (lift3_mem z)

theorem mapsTo_south : MapsTo south univ threeSphere := fun z _ => south_mem z

theorem mapsTo_north : MapsTo north univ threeSphere := fun z _ => north_mem z

theorem proj3_south (z : Space 3) : proj3 (south z) = z := proj3_lift3 z

theorem proj3_neg_north (z : Space 3) : proj3 (-north z) = z := by
  rw [north, neg_neg, proj3_lift3]

theorem south_injective : Function.Injective south :=
  Function.LeftInverse.injective proj3_south

theorem north_injective : Function.Injective north :=
  Function.LeftInverse.injective (g := fun x => proj3 (-x)) proj3_neg_north

theorem contDiff_south : ContDiff ℝ ∞ south := contDiff_lift3

theorem contDiff_north : ContDiff ℝ ∞ north := contDiff_lift3.neg

theorem coordinatesAt_south (z : Space 3) : CoordinatesAt south z :=
  ⟨contDiff_south.contDiffAt, proj3, contDiffAt_proj3 (lift3_mem z) (lift3_ne_pole z),
    Eventually.of_forall proj3_south⟩

theorem coordinatesAt_north (z : Space 3) : CoordinatesAt north z := by
  refine ⟨contDiff_north.contDiffAt, proj3 ∘ Neg.neg, ?_, Eventually.of_forall proj3_neg_north⟩
  have h : ContDiffAt ℝ ∞ proj3 (-north z) := by
    rw [north, neg_neg]
    exact contDiffAt_proj3 (lift3_mem z) (lift3_ne_pole z)
  exact h.comp _ contDiff_neg.contDiffAt

/-! ### The last coordinate -/

theorem south_im (z : Space 3) : (south z).2.im = (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := by
  rw [← radSq_eq_norm]
  rfl

theorem north_im (z : Space 3) : (north z).2.im = -(south z).2.im := rfl

theorem south_im_nonpos : (south z).2.im ≤ 0 ↔ z ∈ closedBall (0 : Space 3) 1 := by
  have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
  rw [south_im, div_le_iff₀ h, zero_mul, sub_nonpos, mem_closedBall_zero_iff,
    sq_le_one_iff₀ (norm_nonneg z)]

theorem south_im_neg : (south z).2.im < 0 ↔ z ∈ ball (0 : Space 3) 1 := by
  have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
  rw [south_im, div_lt_iff₀ h, zero_mul, sub_neg, mem_ball_zero_iff,
    sq_lt_one_iff₀ (norm_nonneg z)]

theorem north_im_nonneg : 0 ≤ (north z).2.im ↔ z ∈ closedBall (0 : Space 3) 1 := by
  rw [north_im, neg_nonneg, south_im_nonpos]

theorem north_im_pos : 0 < (north z).2.im ↔ z ∈ ball (0 : Space 3) 1 := by
  rw [north_im, neg_pos, south_im_neg]

theorem south_proj3 (hx : x ∈ threeSphere) (h : x.2.im < 1) : south (proj3 x) = x := by
  refine lift3_proj3 hx fun hp => ?_
  rw [hp] at h
  simp [pole] at h

theorem north_proj3_neg (hx : x ∈ threeSphere) (h : -1 < x.2.im) :
    north (proj3 (-x)) = x := by
  have h' : (-x).2.im < 1 := by
    change -x.2.im < 1
    linarith
  change -south (proj3 (-x)) = x
  rw [south_proj3 (neg_mem_sphere.mpr hx) h', neg_neg]

/-! ### The images of the unit ball -/

theorem south_image_closedBall :
    south '' closedBall 0 1 = {x | x ∈ threeSphere ∧ x.2.im ≤ 0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨south_mem z, south_im_nonpos.mpr hz⟩
  · rintro ⟨hx, h⟩
    have he := south_proj3 hx (by linarith)
    exact ⟨proj3 x, south_im_nonpos.mp (by rwa [he]), he⟩

theorem south_image_ball :
    south '' ball 0 1 = {x | x ∈ threeSphere ∧ x.2.im < 0} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨south_mem z, south_im_neg.mpr hz⟩
  · rintro ⟨hx, h⟩
    have he := south_proj3 hx (by linarith)
    exact ⟨proj3 x, south_im_neg.mp (by rwa [he]), he⟩

theorem north_image_closedBall :
    north '' closedBall 0 1 = {x | x ∈ threeSphere ∧ 0 ≤ x.2.im} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨north_mem z, north_im_nonneg.mpr hz⟩
  · rintro ⟨hx, h⟩
    have he := north_proj3_neg hx (by linarith)
    exact ⟨proj3 (-x), north_im_nonneg.mp (by rwa [he]), he⟩

theorem north_image_ball :
    north '' ball 0 1 = {x | x ∈ threeSphere ∧ 0 < x.2.im} := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨north_mem z, north_im_pos.mpr hz⟩
  · rintro ⟨hx, h⟩
    have he := north_proj3_neg hx (by linarith)
    exact ⟨proj3 (-x), north_im_pos.mp (by rwa [he]), he⟩

/-! ### Complements and closures -/

theorem north_ball_eq_compl :
    north '' ball 0 1 = threeSphere \ (south '' closedBall 0 1) := by
  rw [north_image_ball, south_image_closedBall]
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_le]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

theorem south_ball_eq_compl :
    south '' ball 0 1 = threeSphere \ (north '' closedBall 0 1) := by
  rw [south_image_ball, north_image_closedBall]
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_le]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

theorem north_closedBall_eq_compl :
    north '' closedBall 0 1 = threeSphere \ (south '' ball 0 1) := by
  rw [north_image_closedBall, south_image_ball]
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

theorem south_closedBall_eq_compl :
    south '' closedBall 0 1 = threeSphere \ (north '' ball 0 1) := by
  rw [south_image_closedBall, north_image_ball]
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

/-- A continuous map sends the closed unit ball onto the closure of the image of the open one. -/
theorem closure_image_unitBall {f : Space 3 → Pair} (hf : Continuous f) :
    closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall (0 : Space 3) 1).image hf).isClosed) ?_
  rw [← closure_ball (0 : Space 3) one_ne_zero]
  exact image_closure_subset_closure_image hf

theorem closure_south_ball : closure (south '' ball 0 1) = south '' closedBall 0 1 :=
  closure_image_unitBall contDiff_south.continuous

theorem closure_north_ball : closure (north '' ball 0 1) = north '' closedBall 0 1 :=
  closure_image_unitBall contDiff_north.continuous

/-- The closure of the complement of the lower closed hemisphere is the upper one. -/
theorem closure_compl_south :
    closure (threeSphere \ (south '' closedBall 0 1)) = north '' closedBall 0 1 := by
  rw [← north_ball_eq_compl, closure_north_ball]

/-- The closure of the complement of the upper closed hemisphere is the lower one. -/
theorem closure_compl_north :
    closure (threeSphere \ (north '' closedBall 0 1)) = south '' closedBall 0 1 := by
  rw [← south_ball_eq_compl, closure_south_ball]

/-- The two closed hemispheres cover the sphere. -/
theorem south_union_north :
    south '' closedBall 0 1 ∪ north '' closedBall 0 1 = threeSphere := by
  rw [south_image_closedBall, north_image_closedBall]
  ext x
  simp only [mem_union, mem_ofPred_eq, ← and_or_left]
  exact and_iff_left (le_total _ _)

/-- The two closed hemispheres meet in the equator `{Im v = 0}`. -/
theorem south_inter_north :
    south '' closedBall 0 1 ∩ north '' closedBall 0 1 =
      {x | x ∈ threeSphere ∧ x.2.im = 0} := by
  rw [south_image_closedBall, north_image_closedBall]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.1, h.2.ge⟩⟩

end Stereo
end Elastic
