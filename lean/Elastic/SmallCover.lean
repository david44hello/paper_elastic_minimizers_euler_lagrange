-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- SmallCover.lean: a filling of a loop from circles with short fibres (Proposition 6.3, Step 6).
-- version 0.10 - Finite irredundant cover, one anchor per circle, then the approximate lift.
public import Elastic.Definitions
public import Elastic.DiscGeometry
public import Elastic.ConvexLift

/-!
# A filling from small circles with short fibres

Let `D = closedBall 0 r` in the plane with boundary circle `S`, and let `R v ⊆ ℝ³` be a nonempty
fibre over each `v ∈ D`. Suppose that every point of `D` is enclosed by a circle of radius less
than `η < r / 10` such that the fibres over the part of the circle in `D` have mutual distances at
most `δ`. Finitely many of these discs cover `D`, and we may assume that no trace on `D` is
contained in another one. Choose an anchor in a fibre over `C i = D ∩ sphere (x i) (a i)`.

* If two of the discs meet in `D`, their circles meet in `D`, so the anchors are `2 * δ`-close.
* If a disc contains `u ∈ S`, its circle meets `S` at distance at most `2 * η` from `u`, so the
  anchor is `3 * δ`-close to `f u`.

The approximate lift over the disc with the parameter `3 * δ` extends `f` to `D` and avoids every
set that has distance at least `12 * δ` from all fibres.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

section Circles

/-- If a convex set meets a ball and is not contained in it, then it meets the sphere. -/
theorem convex_inter_sphere_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set E} (hT : Convex ℝ T) {y : E} {b : ℝ} (hmeet : (T ∩ ball y b).Nonempty)
    (hnot : ¬ T ⊆ ball y b) : (T ∩ sphere y b).Nonempty := by
  obtain ⟨p, hpT, hpb⟩ := hmeet
  obtain ⟨w, hwT, hwb⟩ := not_subset.1 hnot
  obtain ⟨z, hzT, hz⟩ := hT.isPreconnected.intermediate_value hpT hwT
    (f := fun z => dist z y) (continuous_id.dist continuous_const).continuousOn
    ⟨(mem_ball.1 hpb).le, not_lt.1 fun h => hwb (mem_ball.2 h)⟩
  exact ⟨z, hzT, mem_sphere.2 hz⟩

/-- Two small discs that meet in `D`, with traces on `D` that are not contained in each other,
have circles that meet in `D`. -/
theorem circles_meet_of_overlap {r a b : ℝ} {x y : Space 2} (hr : 0 < r)
    (ha : 0 < a) (har : a < r / 10) (hb : 0 < b) (hbr : b < r / 10)
    (hxy : ¬ (closedBall (0 : Space 2) r ∩ ball x a ⊆ closedBall (0 : Space 2) r ∩ ball y b))
    (hyx : ¬ (closedBall (0 : Space 2) r ∩ ball y b ⊆ closedBall (0 : Space 2) r ∩ ball x a))
    (hmeet : (closedBall (0 : Space 2) r ∩ ball x a ∩ ball y b).Nonempty) :
    ((closedBall (0 : Space 2) r ∩ sphere x a) ∩
      (closedBall (0 : Space 2) r ∩ sphere y b)).Nonempty := by
  obtain ⟨p, ⟨hpD, hpx⟩, hpy⟩ := hmeet
  obtain ⟨z, ⟨hzD, hzy⟩, hzx⟩ := convex_inter_sphere_nonempty
    ((convex_closedBall (0 : Space 2) r).inter (convex_ball y b)) ⟨p, ⟨hpD, hpy⟩, hpx⟩
    fun h => hyx fun w hw => ⟨hw.1, h hw⟩
  exact disc_inter_sphere_meets_disc_inter_sphere hr ha har hb hbr hxy hyx
    ⟨z, ⟨hzD, hzx⟩, ball_subset_closedBall hzy⟩

/-- A small disc that contains a point `u` of `∂D` has a point of `∂D` on its circle, and the
distance of this point from `u` is at most the diameter of the disc. -/
theorem exists_boundary_point_on_circle {r a : ℝ} {x u : Space 2} (ha : 0 < a) (har : a < r)
    (hu : u ∈ sphere (0 : Space 2) r) (hux : u ∈ ball x a) :
    ∃ v ∈ sphere (0 : Space 2) r, v ∈ sphere x a ∧ dist u v ≤ 2 * a := by
  obtain ⟨v, hv, hvx⟩ := boundary_inter_closedBall_meets_disc_inter_sphere ha har
    ⟨u, hu, ball_subset_closedBall hux⟩
  refine ⟨v, hv.1, hvx.2, ?_⟩
  linarith [dist_triangle_right u v x, mem_ball.1 hux, mem_sphere.1 hvx.2]

end Circles

section Cover

/-- A disc that is covered by small discs, one around each of its points, is covered by finitely
many of them such that no trace on the disc is contained in another one. -/
theorem exists_finite_irredundant_discs {r : ℝ} {x : Space 2 → Space 2} {a : Space 2 → ℝ}
    (hmem : ∀ p ∈ closedBall (0 : Space 2) r, p ∈ ball (x p) (a p)) :
    ∃ J : Finset (Space 2), (∀ p ∈ J, p ∈ closedBall (0 : Space 2) r) ∧
      closedBall (0 : Space 2) r ⊆ ⋃ i : J, ball (x i) (a i) ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ¬ (closedBall (0 : Space 2) r ∩ ball (x i) (a i) ⊆
        closedBall (0 : Space 2) r ∩ ball (x j) (a j)) := by
  classical
  obtain ⟨t, htD, htcov⟩ := (isCompact_closedBall (0 : Space 2) r).elim_nhds_subcover
    (fun p => ball (x p) (a p)) fun p hp => isOpen_ball.mem_nhds (hmem p hp)
  obtain ⟨J, hJt, hJcov, -, hJirr⟩ := exists_irredundant_subcover (closedBall (0 : Space 2) r)
    (fun p => ball (x p) (a p)) t htcov
  refine ⟨J, fun p hp => htD p (hJt hp), fun z hz => ?_, hJirr⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hJcov hz)
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩

end Cover

section Filling

/-- **A filling from short fibres** (Proposition 6.3, Step 6). Assume the boundary compatibility,
modulus and separation bounds below. If every point of the disc lies in
an open disc of radius less than `η` such that the fibres over its circle have mutual distances at
most `δ`, then `f` extends from the boundary circle to a continuous map on the disc that avoids
`K`. -/
theorem exists_filling_of_short_circles {r δ η : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hηr : η < r / 10) {R : Space 2 → Set (Space 3)}
    (hR : ∀ v ∈ closedBall (0 : Space 2) r, (R v).Nonempty)
    {f : Space 2 → Space 3} (hf : ContinuousOn f (sphere (0 : Space 2) r)) {K : Set (Space 3)}
    (hRf : ∀ v ∈ sphere (0 : Space 2) r, ∀ w ∈ R v, dist w (f v) ≤ δ)
    (hff : ∀ v ∈ sphere (0 : Space 2) r, ∀ u ∈ sphere (0 : Space 2) r,
      dist u v ≤ 2 * η → dist (f v) (f u) ≤ δ)
    (hRK : ∀ v ∈ closedBall (0 : Space 2) r, ∀ w ∈ R v, ∀ k ∈ K, 12 * δ ≤ dist w k)
    (hshort : ∀ p ∈ closedBall (0 : Space 2) r, ∃ x : Space 2, ∃ a : ℝ, 0 < a ∧ a < η ∧
      p ∈ ball x a ∧ ∀ v ∈ closedBall (0 : Space 2) r ∩ sphere x a,
        ∀ u ∈ closedBall (0 : Space 2) r ∩ sphere x a, ∀ b ∈ R v, ∀ b' ∈ R u, dist b b' ≤ δ) :
    ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall (0 : Space 2) r) ∧
      (∀ x ∈ closedBall (0 : Space 2) r, σ x ∉ K) ∧ EqOn σ f (sphere (0 : Space 2) r) := by
  choose! x a ha haη hmem hC using hshort
  obtain ⟨J, hJD, hcover, hirr⟩ := exists_finite_irredundant_discs hmem
  have har : ∀ p ∈ closedBall (0 : Space 2) r, a p < r / 10 := fun p hp => (haη p hp).trans hηr
  have har' : ∀ p ∈ closedBall (0 : Space 2) r, a p < r := fun p hp => by linarith [har p hp]
  -- One anchor for each circle.
  have hanchor : ∀ i : J, ∃ b : Space 3,
      ∃ v ∈ closedBall (0 : Space 2) r ∩ sphere (x i) (a i), b ∈ R v := fun i => by
    have hi := hJD i i.2
    obtain ⟨v, hv⟩ := disc_inter_sphere_nonempty (ha i hi) (har' i hi) ⟨i, hi, hmem i hi⟩
    obtain ⟨b, hb⟩ := hR v hv.1
    exact ⟨b, v, hv, hb⟩
  choose b v hv hb using hanchor
  refine exists_disc_lift (δ := 3 * δ) (by positivity) (fun i : J => isOpen_ball) hcover b hf
    ?_ ?_ ?_
  · intro i k hk
    linarith [hRK (v i) (hv i).1 (b i) (hb i) k hk]
  · intro i j z hz
    have hi := hJD i i.2
    have hj := hJD j j.2
    obtain rfl | hij := eq_or_ne i j
    · simpa using hδ.le
    have hne : (i : Space 2) ≠ j := fun h => hij (Subtype.ext h)
    obtain ⟨w, hwi, hwj⟩ := circles_meet_of_overlap hr (ha i hi) (har i hi) (ha j hj) (har j hj)
      (hirr i i.2 j j.2 hne) (hirr j j.2 i i.2 hne.symm) ⟨z, hz⟩
    obtain ⟨c, hc⟩ := hR w hwi.1
    linarith [dist_triangle_right (b i) (b j) c, hC i hi (v i) (hv i) w hwi (b i) (hb i) c hc,
      hC j hj (v j) (hv j) w hwj (b j) (hb j) c hc]
  · intro i u hu
    have hi := hJD i i.2
    obtain ⟨w, hwS, hwi, huw⟩ := exists_boundary_point_on_circle (ha i hi) (har' i hi) hu.1 hu.2
    have hwD := sphere_subset_closedBall hwS
    obtain ⟨c, hc⟩ := hR w hwD
    have h1 := hC i hi (v i) (hv i) w ⟨hwD, hwi⟩ (b i) (hb i) c hc
    have h2 := hRf w hwS c hc
    have h3 := hff w hwS u hu.1 (by linarith [haη i hi])
    linarith [dist_triangle4 (b i) c (f w) (f u)]

/-- **A point with long fibres on all small circles** (Proposition 6.3, Step 6). Assume the
boundary compatibility, modulus and separation bounds below. If `f` does not
extend from the boundary circle to a continuous map on the disc that avoids `K`, then there is a
point `p` of the disc such that on every circle of radius less than `η` around a disc that contains
`p` there are two points of `D` with preimages at distance greater than `δ`. -/
theorem exists_point_long_circles {r δ η : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hηr : η < r / 10) {R : Space 2 → Set (Space 3)}
    (hR : ∀ v ∈ closedBall (0 : Space 2) r, (R v).Nonempty)
    {f : Space 2 → Space 3} (hf : ContinuousOn f (sphere (0 : Space 2) r)) {K : Set (Space 3)}
    (hRf : ∀ v ∈ sphere (0 : Space 2) r, ∀ w ∈ R v, dist w (f v) ≤ δ)
    (hff : ∀ v ∈ sphere (0 : Space 2) r, ∀ u ∈ sphere (0 : Space 2) r,
      dist u v ≤ 2 * η → dist (f v) (f u) ≤ δ)
    (hRK : ∀ v ∈ closedBall (0 : Space 2) r, ∀ w ∈ R v, ∀ k ∈ K, 12 * δ ≤ dist w k)
    (hfill : ¬ ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall (0 : Space 2) r) ∧
      (∀ x ∈ closedBall (0 : Space 2) r, σ x ∉ K) ∧ EqOn σ f (sphere (0 : Space 2) r)) :
    ∃ p ∈ closedBall (0 : Space 2) r, ∀ x : Space 2, ∀ a : ℝ, 0 < a → a < η → p ∈ ball x a →
      ∃ v ∈ closedBall (0 : Space 2) r ∩ sphere x a,
        ∃ u ∈ closedBall (0 : Space 2) r ∩ sphere x a, ∃ b ∈ R v, ∃ b' ∈ R u, δ < dist b b' := by
  by_contra! h
  exact hfill (exists_filling_of_short_circles hr hδ hηr hR hf hRf hff hRK h)

end Filling

end Elastic
