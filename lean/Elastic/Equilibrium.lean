-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.StressProducts

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius
namespace Elastic

/-- The two stationarity identities for variations of the target and
source, including finiteness of the pairings. -/
def stationary (U : Set (Space 3)) (W : Density 3) (y : Field 3) : Prop :=
  (∀ ψ : Space 3 → Space 3, ContDiff ℝ 1 ψ →
    (∃ K : ℝ, ∀ z, ‖ψ z‖ ≤ K ∧ ‖jac ψ z‖ ≤ K) →
    (∀ x ∈ frontier U, ψ (y.val x) = 0) →
      let f := fun x => pairing (stress W (y.grad x) * (y.grad x).transpose) (jac ψ (y.val x))
      IntegrableOn f U ∧ (∫ x in U, f x) = 0) ∧
  (∀ φ : Space 3 → Space 3, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      let f := fun x => pairing ((W (y.grad x)).toReal • (1 : Mat 3) -
        (y.grad x).transpose * stress W (y.grad x)) (jac φ x)
      IntegrableOn f U ∧ (∫ x in U, f x) = 0)

/-- Ball (2002), Theorem 2.3(i) and (ii), applied together to a global
minimizer with full boundary data. -/
def Published.ballStationary : Prop :=
  ∀ U h, body U h → ∀ W, W1 W → ∀ p q s, 3 < p → 1 < q → 0 < s → W2 W p q s →
    (∃ K : ℝ, 0 < K ∧ ∀ A : Mat 3, 0 < A.det →
      ‖stress W A * A.transpose‖ ≤ K * (1 + (W A).toReal) ∧
      ‖A.transpose * stress W A‖ ≤ K * (1 + (W A).toReal)) →
    ∀ y, admissible U h W y → energy U W y = minimum U h W → stationary U W y

/-- For the two model densities the other two equilibrium identities
survive even when the weak Euler–Lagrange pairing fails. -/
theorem model_stationarity (ball : Published.ballStationary) (withCof : Bool)
    {p s : ℝ} (hp : 3 < p) (hs : 0 < s) {U : Set (Space 3)} {h : Space 3 → Space 3}
    (hb : body U h) {y : Field 3} (hy : admissible U h (modelEnergy withCof p s) y)
    (hm : energy U (modelEnergy withCof p s) y = minimum U h (modelEnergy withCof p s)) :
    stationary U (modelEnergy withCof p s) y := by
  obtain ⟨hw,hg⟩ := modelEnergy_W1_W2 withCof p s hp hs
  exact ball _ _ hb _ hw p _ s hp (by split <;> linarith) hs hg
    (model_stress_products withCof p s hp hs) y hy hm

end Elastic
