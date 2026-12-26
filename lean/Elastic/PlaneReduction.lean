-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Comparison
public import Elastic.StressIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- The analytical argument of Proposition 3.1. To apply it one needs
the weak derivative of the polynomial data and stability of weak derivatives
under addition of smooth, compactly supported vector fields. -/
theorem plane_reduction (ball : Published.ballPlane) (degree : Published.degreePlane)
    (coarea : Published.coareaPlane) (hw : sobolev square 1 comparison)
    (hadd : ∀ y : Field 2, sobolev square 1 y → ∀ φ : Space 2 → Space 2, test square φ →
      ∀ τ : ℝ, sobolev square 1 (variation y τ φ)) : planeTarget := by
  intro p s hp hs hs'
  have hcomp := comparison_admissible hp hs' hw
  have hz := positive_of_admissible hp hcomp
  refine ⟨plane_attained ball hp hs hs' hw, ?_⟩
  intro y hy
  refine ⟨plane_stress degree coarea hp hs hy hz, ?_⟩
  intro φ hφ h0 hm τ hτ
  exact vertical_variation degree hp hz rfl hy hφ h0 hm hτ (hadd y hy.2.2.1 φ hφ τ)

end Elastic
