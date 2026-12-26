-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.LongitudeLift
public import Elastic.PunctureWinding

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

namespace Trefoil

/-- The puncture loop has a lift from which a putative contraction
would give a continuous logarithm for a map of degree two. -/
theorem puncture_nontrivial :
    ¬ (punctureLoop (δ := 1/2) (by norm_num) (by norm_num)).Nullhomotopic := by
  intro h
  obtain ⟨v,b,v₁,b₁,hv,hb,hv0,hv1,hb1,hcurve⟩ := puncture_contraction_lift h
  exact puncture_winding v b hv hb hv0 v₁ b₁ hv1 hb1 hcurve

/-- Noncontractibility of the fibre longitude in the trefoil complement. -/
theorem longitude_nontrivial {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius) :
    ¬ ((fibreIncl univ).comp (longitude h0 hε)).Nullhomotopic :=
  fun h => puncture_nontrivial (punctureLoop_nullhomotopic h0 hε _ _ h)

/-- A continuous disc in the complement cannot bound the longitude. -/
theorem longitude_no_disc {ε : ℝ} (h0 : 0 < ε) (hε : ε ≤ tubeRadius)
    {g : ℂ → ℂ × ℂ} (hg : ContinuousOn g (closedBall 0 1))
    (hm : MapsTo g (closedBall 0 1) (threeSphere \ knot))
    (hb : ∀ z : Circle, g z = longitude h0 hε z) : False :=
  puncture_nontrivial (punctureLoop_nullhomotopic_of_disc h0 hε _ _ hg hm hb)

end Trefoil
end Elastic
