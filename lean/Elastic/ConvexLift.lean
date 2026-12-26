-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- ConvexLift.lean: a continuous approximate lift over a disc, from a finite cover with anchors.
-- version 0.20 - Average over a partition of unity, then a bounded Tietze correction.
public import Elastic.Definitions

/-!
# Approximate lifts from a finite cover

Let `D` be a closed set covered by finitely many open sets `U i`, with an anchor `a i` for each.
Anchors of sets that meet in `D` are `δ`-close. A partition of unity gives a continuous average `g`
of the anchors, and `g x` lies in every convex set that contains the anchors of all `U i ∋ x`.
If `f` is continuous on a closed set `S ⊆ D` and `δ`-close to the anchors there, then `f - g` has
norm at most `δ` on `S`. By Tietze's theorem for closed balls it extends to a continuous map with
the same bound. Adding the extension to `g` gives a continuous map that is equal to `f` on `S` and
`2 * δ`-close to the anchors on `D`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

section General

variable {X E ι : Type*} [TopologicalSpace X] [NormalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Average of the anchors.** At each point of `D` the average lies in every convex set that
contains the anchors of all cover sets through this point. -/
theorem exists_anchorAverage [Finite ι] {D : Set X} (hD : IsClosed D) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : D ⊆ ⋃ i, U i) (a : ι → E) :
    ∃ g : C(X, E), ∀ x ∈ D, ∀ t : Set E, Convex ℝ t → (∀ i, x ∈ U i → a i ∈ t) → g x ∈ t := by
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite hD U hU
    (locallyFinite_of_finite U) hcover
  refine ⟨⟨fun x => ∑ᶠ i, w i x • a i,
    w.continuous_finsum_smul fun _ _ _ => continuousAt_const⟩, ?_⟩
  intro x hx t ht hat
  exact w.finsum_smul_mem_convex (g := fun i _ => a i) hx
    (fun i hi => hat i (hw i (subset_tsupport _ hi))) ht

/-- The average is `δ`-close to each anchor on the corresponding part of `D`. -/
theorem exists_average_near_anchors [Finite ι] {D : Set X} (hD : IsClosed D) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : D ⊆ ⋃ i, U i) (a : ι → E) {δ : ℝ}
    (hclose : ∀ i j, ∀ x ∈ D ∩ U i ∩ U j, dist (a i) (a j) ≤ δ) :
    ∃ g : C(X, E), (∀ i, ∀ x ∈ D ∩ U i, dist (g x) (a i) ≤ δ) ∧
      ∀ x ∈ D, ∀ y : E, (∀ i, x ∈ U i → dist (a i) y ≤ δ) → dist (g x) y ≤ δ := by
  obtain ⟨g, hg⟩ := exists_anchorAverage hD hU hcover a
  have near : ∀ x ∈ D, ∀ y : E, (∀ i, x ∈ U i → dist (a i) y ≤ δ) → dist (g x) y ≤ δ :=
    fun x hx y hy => mem_closedBall.1
      (hg x hx (closedBall y δ) (convex_closedBall y δ) fun i hi => mem_closedBall.2 (hy i hi))
  exact ⟨g, fun i x hx => near x hx.1 (a i) fun j hj => hclose j i x ⟨⟨hx.1, hj⟩, hx.2⟩, near⟩

/-- **Tietze's theorem with a norm bound**, for maps into a finite-dimensional space that are
continuous on a closed set. -/
theorem exists_bounded_extension [FiniteDimensional ℝ E] {S : Set X} (hS : IsClosed S)
    {u : X → E} (hu : ContinuousOn u S) {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ S, ‖u x‖ ≤ δ) :
    ∃ v : C(X, E), (∀ x, ‖v x‖ ≤ δ) ∧ EqOn v u S := by
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : E) hδ
  obtain ⟨v, hv, hvu⟩ := ContinuousMap.exists_forall_mem_restrict_eq hS
    (⟨S.domRestrict u, hu.domRestrict⟩ : C(S, E)) (t := closedBall (0 : E) δ)
    fun x => mem_closedBall_zero_iff.2 (hb x x.2)
  exact ⟨v, fun x => mem_closedBall_zero_iff.1 (hv x), fun x hx => DFunLike.congr_fun hvu ⟨x, hx⟩⟩

/-- **Correction on a closed subset.** A continuous map that is `δ`-close to `f` on `S` can be
moved by at most `δ` so that it agrees with `f` on `S`. -/
theorem exists_boundary_correction [FiniteDimensional ℝ E] {S : Set X} (hS : IsClosed S)
    {f : X → E} (hf : ContinuousOn f S) (g : C(X, E)) {δ : ℝ} (hδ : 0 < δ)
    (hfg : ∀ x ∈ S, dist (g x) (f x) ≤ δ) :
    ∃ σ : C(X, E), (∀ x, dist (σ x) (g x) ≤ δ) ∧ EqOn σ f S := by
  obtain ⟨v, hv, hvS⟩ := exists_bounded_extension hS (hf.sub g.continuous.continuousOn) hδ
    fun x hx => by simpa [dist_eq_norm, norm_sub_rev] using hfg x hx
  refine ⟨g + v, fun x => by simpa [dist_eq_norm] using hv x, fun x hx => ?_⟩
  have hx' : v x = f x - g x := hvS hx
  simp [hx']

/-- **Approximate lift over a closed set.** The map agrees with `f` on `S` and is `2 * δ`-close to
each anchor on the corresponding part of `D`. -/
theorem exists_lift_near_anchors [Finite ι] [FiniteDimensional ℝ E] {D S : Set X}
    (hD : IsClosed D) (hS : IsClosed S) (hSD : S ⊆ D) {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcover : D ⊆ ⋃ i, U i) (a : ι → E) {f : X → E}
    (hf : ContinuousOn f S) {δ : ℝ} (hδ : 0 < δ)
    (hclose : ∀ i j, ∀ x ∈ D ∩ U i ∩ U j, dist (a i) (a j) ≤ δ)
    (hbdry : ∀ i, ∀ x ∈ S ∩ U i, dist (a i) (f x) ≤ δ) :
    ∃ σ : C(X, E), EqOn σ f S ∧ ∀ i, ∀ x ∈ D ∩ U i, dist (σ x) (a i) ≤ 2 * δ := by
  obtain ⟨g, hga, hg⟩ := exists_average_near_anchors hD hU hcover a hclose
  obtain ⟨σ, hσg, hσf⟩ := exists_boundary_correction hS hf g hδ
    fun x hx => hg x (hSD hx) (f x) fun i hi => hbdry i x ⟨hx, hi⟩
  refine ⟨σ, hσf, fun i x hx => ?_⟩
  linarith [dist_triangle (σ x) (g x) (a i), hσg x, hga i x hx]

omit [NormedSpace ℝ E] in
/-- A point that is `2 * δ`-close to an anchor has distance at least `2 * δ` from each point
that is `4 * δ`-far from this anchor. -/
theorem two_mul_le_dist_of_near_anchor {p b k : E} {δ : ℝ} (hp : dist p b ≤ 2 * δ)
    (hk : 4 * δ ≤ dist b k) : 2 * δ ≤ dist p k := by
  linarith [dist_triangle_left b k p]

end General

/-- **Approximate lift over a disc, with bounds.** The map is continuous on the whole plane. On the
disc it is `2 * δ`-close to the anchors and has distance at least `2 * δ` from `K`. -/
theorem exists_disc_lift_dist {ι : Type*} [Finite ι] {r δ : ℝ} (hδ : 0 < δ)
    {U : ι → Set (Space 2)} (hU : ∀ i, IsOpen (U i))
    (hcover : closedBall (0 : Space 2) r ⊆ ⋃ i, U i) (a : ι → Space 3)
    {f : Space 2 → Space 3} (hf : ContinuousOn f (sphere (0 : Space 2) r)) {K : Set (Space 3)}
    (hK : ∀ i, ∀ k ∈ K, 4 * δ ≤ dist (a i) k)
    (hclose : ∀ i j, ∀ x ∈ closedBall (0 : Space 2) r ∩ U i ∩ U j, dist (a i) (a j) ≤ δ)
    (hbdry : ∀ i, ∀ x ∈ sphere (0 : Space 2) r ∩ U i, dist (a i) (f x) ≤ δ) :
    ∃ σ : Space 2 → Space 3, Continuous σ ∧ EqOn σ f (sphere (0 : Space 2) r) ∧
      (∀ i, ∀ x ∈ closedBall (0 : Space 2) r ∩ U i, dist (σ x) (a i) ≤ 2 * δ) ∧
      ∀ x ∈ closedBall (0 : Space 2) r, ∀ k ∈ K, 2 * δ ≤ dist (σ x) k := by
  obtain ⟨σ, hσf, hσa⟩ := exists_lift_near_anchors isClosed_closedBall isClosed_sphere
    sphere_subset_closedBall hU hcover a hf hδ hclose hbdry
  refine ⟨σ, σ.continuous, hσf, hσa, fun x hx k hk => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hx)
  exact two_mul_le_dist_of_near_anchor (hσa i x ⟨hx, hi⟩) (hK i k hk)

/-- **Approximate lift over a disc.** If the anchors have distance at least `4 * δ` from `K`, there
is a continuous map from the disc to the complement of `K` that agrees with `f` on the circle. -/
theorem exists_disc_lift {ι : Type*} [Finite ι] {r δ : ℝ} (hδ : 0 < δ)
    {U : ι → Set (Space 2)} (hU : ∀ i, IsOpen (U i))
    (hcover : closedBall (0 : Space 2) r ⊆ ⋃ i, U i) (a : ι → Space 3)
    {f : Space 2 → Space 3} (hf : ContinuousOn f (sphere (0 : Space 2) r)) {K : Set (Space 3)}
    (hK : ∀ i, ∀ k ∈ K, 4 * δ ≤ dist (a i) k)
    (hclose : ∀ i j, ∀ x ∈ closedBall (0 : Space 2) r ∩ U i ∩ U j, dist (a i) (a j) ≤ δ)
    (hbdry : ∀ i, ∀ x ∈ sphere (0 : Space 2) r ∩ U i, dist (a i) (f x) ≤ δ) :
    ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall (0 : Space 2) r) ∧
      (∀ x ∈ closedBall (0 : Space 2) r, σ x ∉ K) ∧ EqOn σ f (sphere (0 : Space 2) r) := by
  obtain ⟨σ, hσ, hσf, -, hσK⟩ := exists_disc_lift_dist hδ hU hcover a hf hK hclose hbdry
  refine ⟨σ, hσ.continuousOn, fun x hx hmem => ?_, hσf⟩
  have h := hσK x hx (σ x) hmem
  rw [dist_self] at h
  linarith

end Elastic
