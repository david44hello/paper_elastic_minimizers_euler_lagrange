-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PlaneReduction
public import Elastic.PlaneDatum
public import Elastic.PlanarDegree

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- Proposition 3.1. The external inputs are planar existence and
weighted scalar coarea. The proof derives boundary invariance in the plane. -/
theorem proposition_3_1 (ball : Published.ballPlane)
    (coarea : Published.coareaPlane) : planeTarget :=
  plane_reduction ball Planar.degree_plane coarea datum_sobolev
    (fun _ hy _ hφ τ => variation_sobolev hy hφ τ)

/-- A genuinely nonconstant finite-energy example with a collapsed line,
an interior point on that line, and a regular point of positive determinant. -/
theorem comparison_example :
    admissible square datum (planeDensity 3 (1/4)) comparison ∧
    (0 : Space 2) ∈ square ∧
    comparison.val 0 = 0 ∧
    comparison.val (!₂[0, 1/2]) = 0 ∧
    (∃ x ∈ square, 0 < (comparison.grad x).det ∧ comparison.val x ≠ 0) := by
  refine ⟨comparison_admissible (by norm_num) (by norm_num) datum_sobolev, ?_, ?_, ?_, ?_⟩
  · norm_num [square]
  · ext i; fin_cases i <;> simp [comparison, datum]
  · ext i; fin_cases i <;> simp [comparison, datum]
  · refine ⟨!₂[1/2, 0], ?_, ?_, ?_⟩
    · norm_num [square]
    · rw [comparison_det]
      norm_num
    · intro h
      have := congrArg (fun v : Space 2 => v 0) h
      norm_num [comparison, datum] at this

/-- The two endpoints of the vertical diameter of the square have the
same prescribed boundary value. -/
theorem datum_not_injOn : ¬ InjOn datum (frontier square) := by
  let f : ℝ → Space 2 := fun t => !₂[0,t]
  have h : MapsTo f (Ioo (-1) 1) square := by
    intro t ht
    exact ⟨by change |(0 : ℝ)| < 1; norm_num,abs_lt.mpr ht⟩
  have hc : MapsTo f (Icc (-1) 1) (closure square) := by
    rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact h.closure (by unfold f; fun_prop)
  have hfr (t : ℝ) (ht : |t| = 1) : f t ∈ frontier square := by
    rw [square_open.frontier_eq]
    exact ⟨hc (abs_le.mp ht.le),fun hx => ht.not_lt hx.2⟩
  intro hi
  have he : datum (f (-1)) = datum (f 1) := by
    ext i
    fin_cases i <;> simp [f,datum]
  have hc' := congrArg (fun x : Space 2 => x 1)
    (hi (hfr (-1) (by norm_num)) (hfr 1 (by norm_num)) he)
  norm_num [f] at hc'

end Elastic
