-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.SmallCover
public import Elastic.Collar
public import Elastic.Slices
public import Elastic.Selection

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

def horizontal (t : ℝ) (v : Space 2) : Space 3 := !₂[v 0, v 1, t]

theorem horizontal_isometry (t : ℝ) : Isometry (horizontal t) := by
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [EuclideanSpace.real_norm_sq_eq, horizontal, Fin.sum_univ_succ]

/-- The conditions on a single disc at height t after the small-gap
estimate and the topological obstruction have been established. -/
def obstructed (F : Space 3 → Space 3) (Q H : Set (Space 3)) (δ η t : ℝ) : Prop :=
  ∃ r : ℝ, (t,r) ∈ box ∧ 0 < r ∧ η < r/10 ∧
    (∀ v ∈ closedBall (0:Space 2) r, ∃ x, F x = horizontal t v) ∧
    (∀ v ∈ closedBall (0:Space 2) r, ∀ x, F x = horizontal t v →
      x ∈ Q ∧ ∀ k ∈ H, 12*δ ≤ dist x k) ∧
    ∃ f : Space 2 → Space 3, ContinuousOn f (sphere 0 r) ∧
      (∀ v ∈ sphere (0:Space 2) r, ∀ x, F x = horizontal t v → dist x (f v) ≤ δ) ∧
      (∀ v ∈ sphere (0:Space 2) r, ∀ u ∈ sphere (0:Space 2) r,
        dist u v ≤ 2*η → dist (f v) (f u) ≤ δ) ∧
      ¬ ∃ σ : Space 2 → Space 3, ContinuousOn σ (closedBall 0 r) ∧
        (∀ x ∈ closedBall (0:Space 2) r, σ x ∉ H) ∧ EqOn σ f (sphere 0 r)

/-- The length lower bound on the part of each circle inside the selected disc. -/
def longDiscArcs (F : Space 3 → Space 3) (K : Set (Space 3)) (T : Set ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ T, ∃ r : ℝ, (t,r) ∈ box ∧ ∃ p ∈ closedBall (0 : Space 2) r,
    ∀ z : Space 2, ∀ a ∈ Ioo (dist z p) c, ENNReal.ofReal c ≤
      (μH[1] : Measure (Space 3)) (K ∩ F ⁻¹' (horizontal t '' (closedBall 0 r ∩ sphere z a)))

/-- The geometric conclusion of Proposition 6.3 for the pasted map F. -/
def discPinch (U : Set (Space 3)) (F : Space 3 → Space 3) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ ∃ T : Set ℝ, MeasurableSet T ∧ 0 < volume T ∧
    T ⊆ Ioo (-(1/16)) (1/16) ∧ ∃ c : ℝ, 0 < c ∧ longDiscArcs F K T c

/-- Proposition 6.3, Steps 6–7. The compact core and radius bound work
for every height. The centre is allowed to vary with the chosen height. -/
theorem pinch_from_obstruction {U Q H : Set (Space 3)} {F : Space 3 → Space 3}
    (hQ : IsCompact Q) (hU : IsOpen U) (hf : Continuous F) (hi : InjOn F (Q \ U))
    (hconn : ∀ S, IsCompact S → IsConnected S → IsConnected (F ⁻¹' S))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {T : Set ℝ} (hT : ∀ t ∈ T, obstructed F Q H δ η t) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ longDiscArcs F K T c := by
  obtain ⟨K,hK,hkc,c,hc,_,hshort⟩ := short_preimages hQ hU hf hi hδ
  refine ⟨K,hK,hkc,min c η,lt_min hc hη,?_⟩
  intro t ht
  obtain ⟨r,hbox,hr,hηr,hR,ha,f,hf',hRf,hff,hfill⟩ := hT t ht
  let R := fun v => {x | F x = horizontal t v}
  obtain ⟨p,hp,hp'⟩ := exists_point_long_circles hr hδ hηr (R := R)
    hR hf' hRf hff (fun v hv w hw => (ha v hv w hw).2) hfill
  refine ⟨r,hbox,p,hp,?_⟩
  intro z a hrad
  have ha0 := dist_nonneg.trans_lt hrad.1
  have hac := (lt_min_iff.mp hrad.2).1
  have haη := (lt_min_iff.mp hrad.2).2
  have hpz : p ∈ ball z a := by rw [mem_ball, dist_comm]; exact hrad.1
  let D := closedBall (0:Space 2) r ∩ sphere z a
  let S := horizontal t '' D
  have hsc : IsCompact S := (isCompact_disc_inter_sphere r a z).image (horizontal_isometry t).continuous
  have hsconn : IsConnected S :=
    (isConnected_disc_inter_sphere ha0 (by linarith : a < r) ⟨p,hp,hpz⟩).image _
      (horizontal_isometry t).continuous.continuousOn
  have hsub : F ⁻¹' S ⊆ Q := by
    rintro x ⟨v,hv,hv'⟩
    exact (ha v hv.1 x hv'.symm).1
  have hdiam : diam S ≤ 2*c := by
    rw [show S = horizontal t '' D from rfl, (horizontal_isometry t).diam_image]
    exact (diam_disc_inter_sphere_le ha0.le z).trans (by linarith)
  have hmu : ENNReal.ofReal c ≤ (μH[1] : Measure (Space 3)) (K ∩ F ⁻¹' S) := by
    by_contra! hl
    have hd := hshort S hsc hsub (hconn S hsc hsconn) hdiam hl
    obtain ⟨v,hv,u,hu,b,hb,b',hb',hdist⟩ := hp' z a ha0 haη hpz
    have hbS : b ∈ F ⁻¹' S := ⟨v,hv,Eq.symm hb⟩
    have hbS' : b' ∈ F ⁻¹' S := ⟨u,hu,Eq.symm hb'⟩
    exact (hdist.trans_le (dist_le_diam_of_mem (hQ.isBounded.subset hsub) hbS hbS')).not_ge hd.le
  exact (ENNReal.ofReal_le_ofReal (min_le_left c η)).trans hmu

theorem longDiscArcs.whole {F : Space 3 → Space 3} {y : Field 3} {K : Set (Space 3)}
    {T : Set ℝ} {c : ℝ} (hl : longDiscArcs F K T c) (he : EqOn F y.val K) :
    longCircles y K T c := by
  intro t ht
  obtain ⟨r,_,p,_,hp⟩ := hl t ht
  refine ⟨p,?_⟩
  intro z a hrad
  rw [circleMeasure, Measure.restrict_apply_univ]
  refine (hp z a hrad).trans (measure_mono ?_)
  rintro x ⟨hx,v,hv,hv'⟩
  refine ⟨hx,?_⟩
  change cyl z (y.val x) = (t,a)
  rw [← he hx, ← hv']
  have hdist := mem_sphere.mp hv.2
  have heq : proj (horizontal t v) = v := by
    ext i
    fin_cases i <;> rfl
  rw [cyl, heq, hdist]
  rfl

end Elastic
