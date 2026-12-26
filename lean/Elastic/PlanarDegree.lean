-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PlanarMeasure
public import Elastic.ProductTests
public import Elastic.ZeroWedge

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius
namespace Elastic.Planar

/-- Integrate products of continuous test functions against the pushforward
Jacobian measures. Taking one primitive in each target coordinate turns the
integrands into determinants, whose integrals agree by boundary invariance. -/
theorem degree_plane : Published.degreePlane := by
  intro p hp y z hy hz he S hS
  let _ := image_finite hp hy
  let _ := image_finite hp hz
  have hi : imageMass y = imageMass z := by
    apply measure_eq_of_product_tests
    intro f g hf hg hf₀ hg₀ hf₁ hg₁
    rw [test_image hp hy hf hg hf₀ hg₀ hf₁ hg₁,test_image hp hz hf hg hf₀ hg₀ hf₁ hg₁]
    apply wedge_boundary
    · intro u v hu
      exact zero_wedge square_open bounded u.cont v.cont hu u.lp v.lp u.weak v.weak
    · intro x hx
      change weight f (y.val x 0) = weight f (z.val x 0)
      rw [he hx]
    · intro x hx
      change weight g (y.val x 1) = weight g (z.val x 1)
      rw [he hx]
  rw [← imageMass_apply hy hS,← imageMass_apply hz hS,hi]

end Elastic.Planar
