-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Selection
public import Elastic.Noninjectivity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

variable {y : Field 3} {F g : Space 3 → Space 3} {U : Set (Space 3)}
    {e t r δ : ℝ}

def planeArc (e t r : ℝ) : Set (Space 3) :=
  {x | cyl 0 x = (t,r)} ∩ gapRegion e

def gapSource (e : ℝ) (y : Field 3) (U : Set (Space 3)) :=
  U ∩ y.val ⁻¹' gapRegion e

theorem gap_length (he : EqOn F y.val U)
    (hfin : (F ⁻¹' planeArc e t r \ U).Finite) :
    (μH[1] : Measure (Space 3)) (F ⁻¹' planeArc e t r) ≤
    circleMeasure y (gapSource e y U) 0 t r univ := by
  let S := F ⁻¹' planeArc e t r
  have := Measure.nullSingletonClass_hausdorff (Space 3) (show (0:ℝ) < 1 from zero_lt_one)
  have hnull : (μH[1] : Measure (Space 3)) (S \ U) = 0 := hfin.countable.measure_zero _
  have hsub : S ⊆ (gapSource e y U ∩ {x | cyl 0 (y.val x) = (t,r)}) ∪ (S \ U) := by
    intro x hx
    by_cases hu : x ∈ U
    · left
      have hh : cyl 0 (F x) = (t,r) ∧ F x ∈ gapRegion e := hx
      rw [he hu] at hh
      exact ⟨⟨hu,hh.2⟩,hh.1⟩
    · exact Or.inr ⟨hx,hu⟩
  rw [circleMeasure, Measure.restrict_apply_univ]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))

theorem horizontal_cyl (t : ℝ) (v : Space 2) : cyl 0 (horizontal t v) = (t, ‖v‖) := by
  have hp : proj (horizontal t v) = v := by ext i; fin_cases i <;> rfl
  rw [cyl, hp, dist_zero_right]
  rfl

/-- Outside the gap the extension has the prescribed inverse. Over the gap
its connected preimage is short and only finitely many points are exterior.
An exterior endpoint anchors the entire lift. -/
theorem near_boundary_lift
    (he : EqOn F y.val U) (hδ : 0 < δ)
    (hcon : IsConnected (F ⁻¹' planeArc e t r))
    (hfin : (F ⁻¹' planeArc e t r \ U).Finite)
    (hanchor : ∃ q ∈ planeArc e t r, F (g q) = q)
    (hg : ∀ v ∈ planeArc e t r, ∀ w ∈ planeArc e t r, dist (g v) (g w) ≤ δ/2)
    (hout : ∀ z, cyl 0 z = (t,r) → z ∉ gapRegion e → ∀ x, F x = z → x = g z)
    (hshort : circleMeasure y (gapSource e y U) 0 t r univ < ENNReal.ofReal (δ/2)) :
    ∀ v ∈ sphere (0:Space 2) r, ∀ x, F x = horizontal t v →
      dist x (g (horizontal t v)) ≤ δ := by
  intro v hv x hx
  have hvr : cyl 0 (horizontal t v) = (t,r) := by
    rw [horizontal_cyl, mem_sphere_zero_iff_norm.mp hv]
  by_cases hgap : horizontal t v ∈ gapRegion e
  · have hv' : horizontal t v ∈ planeArc e t r := ⟨hvr,hgap⟩
    obtain ⟨q,hq,hq'⟩ := hanchor
    have h₁ : x ∈ F ⁻¹' planeArc e t r := by rw [mem_preimage,hx]; exact hv'
    have h₂ : g q ∈ F ⁻¹' planeArc e t r := by rw [mem_preimage,hq']; exact hq
    have hdist := (hcon.isPreconnected.edist_le_hausdorffMeasure h₁ h₂).trans_lt
      ((gap_length he hfin).trans_lt hshort)
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)] at hdist
    linarith [dist_triangle x (g q) (g (horizontal t v)), hg q hq _ hv']
  · rw [hout _ hvr hgap x hx, dist_self]
    exact hδ.le

/-- Separation on the original body from a uniform modulus, stable under
an approximation of the knot by points of the exterior. -/
theorem knot_separation {H Q : Set (Space 3)} {κ : ℝ}
    (hmod : ∀ x ∈ Q, ∀ w ∈ Q, dist x w < κ → dist (F x) (F w) < 3/20)
    (hnear : ∀ k ∈ H, ∃ w ∈ Q, dist k w ≤ κ/4 ∧ ‖proj (F w)‖ = 1)
    (hr : r ≤ 17/20) (hδ : 12*δ ≤ 3*κ/4) (t : ℝ) :
    ∀ v ∈ closedBall (0:Space 2) r, ∀ x ∈ Q, F x = horizontal t v →
      ∀ k ∈ H, 12*δ ≤ dist x k := by
  intro v hv x hx hxv k hk
  obtain ⟨w,hw,hkw,hw'⟩ := hnear k hk
  have hge : κ ≤ dist x w := by
    by_contra! hlt
    have hd := hmod _ hx _ hw hlt
    have hproj : dist (proj (F x)) (proj (F w)) ≤ dist (F x) (F w) := by
      rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp [EuclideanSpace.real_norm_sq_eq, proj, Fin.sum_univ_succ]
      positivity
    have hp : proj (F x) = v := by rw [hxv]; ext i; fin_cases i <;> rfl
    have h := norm_sub_norm_le (proj (F w)) (proj (F x))
    rw [← dist_eq_norm, dist_comm, hw', hp] at h
    rw [hp] at hproj
    linarith [mem_closedBall_zero_iff.mp hv]
  linarith [dist_triangle x k w]

end Elastic
