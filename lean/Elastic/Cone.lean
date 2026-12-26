-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal Matrix.Norms.Frobenius
namespace Elastic.Cone

abbrev V := Space 3

/-- At time t expand a fixed averaging ball from the point x. -/
def step (x c : V) (r t : ℝ) (v : V) : V := x + t • ((c - x) + r • v)

def avg (φ u : V → ℝ) (x c : V) (r t : ℝ) : ℝ :=
  ∫ v, φ v * u (step x c r t v)

def velocity (φ : V → ℝ) (g : V → Fin 3 → ℝ) (x c : V) (r t : ℝ) : ℝ :=
  ∫ v, φ v * ∑ j, g (step x c r t v) j * ((c - x) + r • v) j

end Elastic.Cone
