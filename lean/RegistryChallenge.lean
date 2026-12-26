-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped ContDiff Matrix.Norms.Frobenius
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Density (n : ℕ) := Mat n → ℝ≥0∞

variable {n : ℕ}

/-- We keep a representative of the weak derivative together with the map.
Admissibility enforces the distributional identities on the open domain. -/
structure Field (n : ℕ) where
  val : Space n → Space n
  grad : Space n → Mat n

def basisVec (i : Fin n) : Space n := EuclideanSpace.single i 1

def jac (f : Space n → Space n) (x : Space n) : Mat n :=
  Matrix.of fun i j => fderiv ℝ f x (basisVec j) i

def test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (Space n)) (φ : Space n → E) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def weakGradient (U : Set (Space n)) (y : Field n) : Prop :=
  ∀ φ : Space n → ℝ, test U φ → ∀ i j : Fin n,
    (∫ x in U, y.val x i * fderiv ℝ φ x (basisVec j)) =
      -(∫ x in U, y.grad x i j * φ x)

def sobolev (U : Set (Space n)) (p : ℝ) (y : Field n) : Prop :=
  MemLp y.val (.ofReal p) (volume.restrict U) ∧
  MemLp y.grad (.ofReal p) (volume.restrict U) ∧ weakGradient U y

def energy (U : Set (Space n)) (W : Density n) (y : Field n) : ℝ≥0∞ :=
  ∫⁻ x in U, W (y.grad x)

/-- In the supercritical ranges we use the continuous representative on the
closed body, so boundary equality is pointwise. -/
def admissible (U : Set (Space n)) (h : Space n → Space n)
    (W : Density n) (y : Field n) : Prop :=
  ContinuousOn y.val (closure U) ∧ EqOn y.val h (frontier U) ∧
    sobolev U 1 y ∧ energy U W y < ⊤

def minimum (U : Set (Space n)) (h : Space n → Space n) (W : Density n) : ℝ≥0∞ :=
  ⨅ y : Field n, ⨅ _ : admissible U h W y, energy U W y

def attained (U : Set (Space n)) (h : Space n → Space n) (W : Density n) : Prop :=
  ∃ y : Field n, admissible U h W y ∧ energy U W y = minimum U h W

def variation (y : Field n) (τ : ℝ) (φ : Space n → Space n) : Field n :=
  ⟨fun x => y.val x + τ • φ x, fun x => y.grad x + τ • jac φ x⟩

def cof (A : Mat n) : Mat n := A.adjugate.transpose

def stress (W : Density n) (A : Mat n) : Mat n :=
  Matrix.of fun i j => fderiv ℝ (fun B => (W B).toReal) A (Matrix.single i j 1)

def pairing (A B : Mat n) : ℝ := ∑ i, ∑ j, A i j * B i j

def square : Set (Space 2) := {x | |x 0| < 1 ∧ |x 1| < 1}

def datum (x : Space 2) : Space 2 := !₂[x 0, x 0 ^ 2 * x 1]

def planeDensity (p s : ℝ) (A : Mat 2) : ℝ≥0∞ :=
  if 0 < A.det then ENNReal.ofReal (‖A‖ ^ p + A.det ^ (-s)) else ⊤

def locallyL1 (U : Set (Space n)) (F : Space n → Mat n) : Prop :=
  ∀ i j, LocallyIntegrableOn (fun x => F x i j) U

def planeStatement (p s : ℝ) : Prop :=
  attained square datum (planeDensity p s) ∧
    ∀ y : Field 2, admissible square datum (planeDensity p s) y →
      ¬ locallyL1 square (fun x => stress (planeDensity p s) (y.grad x)) ∧
      ∀ φ : Space 2 → Space 2, test square φ → (∀ x, φ x 0 = 0) →
        (∃ x ∈ square, y.val x 0 = 0 ∧ φ x 1 ≠ 0) → ∀ τ : ℝ, τ ≠ 0 →
          energy square (planeDensity p s) (variation y τ φ) = ⊤

/-- Convexity of the finite-height epigraph allows extended values. -/
def polyconvex (W : Density 3) : Prop :=
  ∃ g : Mat 3 × Mat 3 × ℝ → ℝ≥0∞,
    Convex ℝ {z : (Mat 3 × Mat 3 × ℝ) × ℝ | 0 ≤ z.2 ∧ g z.1 ≤ ENNReal.ofReal z.2} ∧
    ∀ A, W A = g (A, cof A, A.det)

def W1 (W : Density 3) : Prop :=
  polyconvex W ∧ (∀ A : Mat 3, 0 < A.det → W A < ⊤) ∧
    ContDiffOn ℝ 1 (fun A => (W A).toReal) {A | 0 < A.det} ∧
    (∀ A : Mat 3, A.det ≤ 0 → W A = ⊤) ∧
    ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ A : Mat 3, 0 < A.det → A.det < ε → ENNReal.ofReal M ≤ W A

def smoothIso (D : Set (Space 3)) (f : Space 3 → Space 3) : Prop :=
  ∃ g : Space 3 → Space 3, LeftInvOn g f D ∧
    (∃ V, IsOpen V ∧ D ⊆ V ∧ ContDiffOn ℝ ∞ f V) ∧
    (∃ V, IsOpen V ∧ f '' D ⊆ V ∧ ContDiffOn ℝ ∞ g V)

def body (U : Set (Space 3)) (h : Space 3 → Space 3) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧
    (∃ f, smoothIso (closedBall 0 1) f ∧ f '' ball 0 1 = U ∧
      f '' closedBall 0 1 = closure U) ∧
    smoothIso (closure U) h ∧ ∀ x ∈ closure U, 0 < (jac h x).det

def nearMin (U : Set (Space 3)) (h : Space 3 → Space 3) (W : Density 3) : Prop :=
  ∀ y : Field 3, admissible U h W y → energy U W y ≤ minimum U h W + 1 →
    (¬ locallyL1 U (fun x => stress W (y.grad x))) ∧
    (∃ φ : Space 3 → Space 3, test U φ ∧
      ¬ IntegrableOn (fun x => pairing (stress W (y.grad x)) (jac φ x)) U) ∧
    essInf (fun x => (y.grad x).det) (volume.restrict U) = 0 ∧
    ¬ InjOn y.val (closure U)

def lipInf (U : Set (Space 3)) (h : Space 3 → Space 3) (W : Density 3) : ℝ≥0∞ :=
  ⨅ y : Field 3, ⨅ _ : admissible U h W y ∧ ∃ L, LipschitzOnWith L y.val U, energy U W y

def gap (U : Set (Space 3)) (h : Space 3 → Space 3) (W : Density 3) : Prop :=
  minimum U h W < lipInf U h W ∧ lipInf U h W < ⊤

def W2 (W : Density 3) (p q s : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A : Mat 3, 0 < A.det →
    c * (‖A‖ ^ p + ‖cof A‖ ^ q + A.det ^ (-s)) - C ≤ (W A).toReal ∧
    (W A).toReal ≤ C * (1 + ‖A‖ ^ p + ‖cof A‖ ^ p + A.det ^ (-s))

def W3 (W : Density 3) (s : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ A : Mat 3, 0 < A.det →
    c * A.det ^ (-s - 1) * ‖cof A‖ - C * (1 + (W A).toReal) ≤ ‖stress W A‖

/-- Excludes every open metric ball. The diffeomorphism is part of `body`. -/
def nonRound (U : Set (Space 3)) : Prop :=
  ∀ a : Space 3, ∀ r : ℝ, U ≠ ball a r

def mainStatement (W : Density 3) : Prop :=
  ∃ U h, body U h ∧ nonRound U ∧ attained U h W ∧ nearMin U h W

def lavrentievStatement (W : Density 3) (s : ℝ) : Prop :=
  ∃ U h, body U h ∧ nonRound U ∧ attained U h W ∧ gap U h W ∧
    ((∃ q : ℝ, 2 < q ∧ 1 / (q - 2) ≤ s ∧
      ∃ p : ℝ, 3 < p ∧ q ≤ p ∧ s < p / (p - 2) ∧ W2 W p q s ∧ W3 W s) → nearMin U h W)

/-- The two model densities, with or without the cofactor term. -/
def modelEnergy (withCof : Bool) (p s : ℝ) (A : Mat 3) : ℝ≥0∞ :=
  if 0 < A.det then
    ENNReal.ofReal (‖A‖ ^ p + (if withCof then ‖cof A‖ ^ p else 0) + A.det ^ (-s))
  else ⊤

/-- Proposition 3.1, including every nonzero multiple of each smooth compactly
supported vertical test satisfying the point condition in `planeStatement`. -/
def planeTarget : Prop :=
  ∀ p s : ℝ, 2 < p → 0 < s → s < 1/2 → planeStatement p s

/-- Theorem 1.1, including the near-minimizer assertion. -/
def mainTarget : Prop :=
  ∀ p q s : ℝ, 3 < p → 2 < q → q ≤ p → 1/(q-2) ≤ s → s < p/(p-2) →
    ∀ W, W1 W → W2 W p q s → W3 W s → mainStatement W

/-- Theorem 1.2 with the simultaneous conclusion in the overlap. -/
def lavrentievTarget : Prop :=
  ∀ p q s : ℝ, 3 < p → 1 < q → q ≤ p → 1 ≤ s → s < p/(p-2) →
    ∀ W, W1 W → W2 W p q s → lavrentievStatement W s

def volumeJac {n : ℕ} (y : Field n) (x : Space n) : ℝ≥0∞ :=
  ENNReal.ofReal (y.grad x).det

def rowLength (y : Field 2) (x : Space 2) : ℝ≥0∞ :=
  ENNReal.ofReal ‖(!₂[y.grad x 0 0, y.grad x 0 1] : Space 2)‖

def level (y : Field 2) (K : Set (Space 2)) (t : ℝ) : Measure (Space 2) :=
  (μH[1] : Measure (Space 2)).restrict (K ∩ {x | y.val x 0 = t})

/-- Sobolev fields continuous on the closed square with gradient in Lᵖ and
positive determinant almost everywhere in the interior. -/
def positiveSquare (p : ℝ) (y : Field 2) : Prop :=
  ContinuousOn y.val (closure square) ∧ sobolev square 1 y ∧
  (∫⁻ x in square, ENNReal.ofReal ‖y.grad x‖ ^ p) < ⊤ ∧
  ∀ᵐ x ∂volume.restrict square, 0 < (y.grad x).det

namespace Published

/-- The planar case of Ball's existence theorem, specialized to the
convex function of (A,det A) in Proposition 3.1 and arbitrary continuous data.
The hypotheses still require an admissible comparison field. -/
def ballPlane : Prop :=
  ∀ (p s : ℝ), 2 < p → 0 < s → ∀ h : Space 2 → Space 2,
    ContinuousOn h (closure square) →
    (∃ y, admissible square h (planeDensity p s) y) →
    attained square h (planeDensity p s)

/-- Ball (2002), Theorem 2.1. Full displacement on a body as in `body`, a
nonempty admissible class and W1 with the displayed quadratic and cofactor
lower bound and p-coercivity for p > 3. -/
def ballSpace : Prop :=
  ∀ W : Density 3, W1 W →
    (∃ c C : ℝ, 0 < c ∧ ∀ A : Mat 3, 0 < A.det →
      c * (‖A‖ ^ 2 + ‖cof A‖ ^ (3/2 : ℝ)) - C ≤ (W A).toReal) →
    (∃ p c C : ℝ, 3 < p ∧ 0 < c ∧ ∀ A : Mat 3, 0 < A.det →
      c * ‖A‖ ^ p - C ≤ (W A).toReal) →
    ∀ U h, body U h → (∃ y, admissible U h W y) → attained U h W

/-- Integral degree formula and boundary invariance (Fonseca and Gangbo).
Two continuous representatives on the closed square have gradients in Lᵖ
for p > 2, positive determinant almost everywhere and common trace. -/
def degreePlane : Prop :=
  ∀ (p : ℝ), 2 < p → ∀ y z, positiveSquare p y → positiveSquare p z →
    EqOn y.val z.val (frontier square) →
    ∀ V : Set (Space 2), MeasurableSet V →
      (∫⁻ x in square ∩ y.val ⁻¹' V, volumeJac y x) =
      ∫⁻ x in square ∩ z.val ⁻¹' V, volumeJac z x

/-- Malý, Swanson and Ziemer, scalar coarea for the continuous first
coordinate of a Sobolev map, in its weighted form on compact subsets. -/
def coareaPlane : Prop :=
  ∀ (p : ℝ), 2 < p → ∀ y, positiveSquare p y →
    ∀ K, IsCompact K → K ⊆ square →
    ∀ f : Space 2 → ℝ≥0∞, AEMeasurable f (volume.restrict K) →
      (∀ᵐ t, AEMeasurable f (level y K t)) ∧
      AEMeasurable (fun t => ∫⁻ x, f x ∂level y K t) volume ∧
      (∫⁻ t, ∫⁻ x, f x ∂level y K t) = ∫⁻ x in K, f x * rowLength y x

end Published

def volumeFormula (Y : Field 3) : Prop :=
  ∀ S : Set (Space 3), MeasurableSet S →
    (volume.withDensity (volumeJac Y)) (Y.val ⁻¹' S) = volume S

def gradientEnergy (K : Set (Space 3)) (p : ℝ) (Y : Field 3) :=
  ∫⁻ x in K, ENNReal.ofReal (‖Y.grad x‖ ^ p)

/-- Local Sobolev regularity and positivity in Section 2. Supercriticality
and agreement with the identity outside a compact set are imposed separately. -/
def globalField (p : ℝ) (Y : Field 3) : Prop :=
  Continuous Y.val ∧ weakGradient univ Y ∧ AEStronglyMeasurable Y.grad volume ∧
    (∀ K : Set (Space 3), IsCompact K → gradientEnergy K p Y < ⊤) ∧
    (∀ᵐ x, 0 < (Y.grad x).det)

def localDegree (Y : Field 3) : Prop :=
  ∀ O : Set (Space 3), IsOpen O → Bornology.IsBounded O →
    ∀ (z : Space 3) (r : ℝ), 0 < r → Disjoint (ball z r) (Y.val '' frontier O) →
      ∃ d : ℤ, (volume.withDensity (volumeJac Y)) (O ∩ Y.val ⁻¹' ball z r) =
        ENNReal.ofReal (d : ℝ) * volume (ball z r)

/-- Degree on target balls disjoint from the boundary image and the global
Jacobian formula for `globalField p`, p > 3, equal to the identity outside a compact set. -/
def Published.degreeSpace : Prop :=
  ∀ p : ℝ, 3 < p → ∀ Y, globalField p Y →
    ∀ Q : Set (Space 3), IsCompact Q → (∀ x ∉ Q, Y.val x = x) →
      volumeFormula Y ∧ localDegree Y

def weakPartial (U : Set (Space n)) (u g : Space n → ℝ) (j : Fin n) : Prop :=
  ∀ φ : Space n → ℝ, test U φ →
    (∫ x in U, u x * fderiv ℝ φ x (basisVec j)) = -(∫ x in U, g x * φ x)

def weakJacobian (U : Set (Space 3)) (F : Space 3 → Space 2)
    (D : Space 3 → Matrix (Fin 2) (Fin 3) ℝ) : Prop :=
  ∀ i j, weakPartial U (fun x => F x i) (fun x => D x i j) j

def radialPlane : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ioi 0))

abbrev Rect := Matrix (Fin 2) (Fin 3) ℝ

/-- The vector of signed two by two minors, in cross-product order. -/
def minors (A : Rect) : Space 3 :=
  !₂[A 0 1 * A 1 2 - A 0 2 * A 1 1,
     A 0 2 * A 1 0 - A 0 0 * A 1 2,
     A 0 0 * A 1 1 - A 0 1 * A 1 0]

def pairMap (f : Space 3 → Space 2) (x : Space 3) : ℝ × ℝ :=
  (f x 0, f x 1)

def sliceMeasure (f : Space 3 → Space 2) (K : Set (Space 3)) (v : ℝ × ℝ) :=
  (μH[1] : Measure (Space 3)).restrict (K ∩ {x | pairMap f x = v})

/-- Malý–Swanson–Ziemer, weighted vector coarea, with the second coordinate
nonnegative. Null sets of values, including height-radius pairs with
second coordinate zero, can be discarded. The maps are continuous and locally Sobolev
with p > 2 and derivative in Lᵖ on the entire open set U. -/
def Published.coareaSpace : Prop :=
  ∀ (U : Set (Space 3)), IsOpen U → ∀ p : ℝ, 2 < p →
    ∀ (f : Space 3 → Space 2) (D : Space 3 → Rect),
    ContinuousOn f U → (∀ x ∈ U, 0 ≤ f x 1) → weakJacobian U f D →
    MemLp D (ENNReal.ofReal p) (volume.restrict U) →
    (∀ K ⊆ U, IsCompact K → MemLp f (ENNReal.ofReal p) (volume.restrict K)) →
    ∀ K ⊆ U, MeasurableSet K →
    ∀ w : Space 3 → ℝ≥0∞, AEMeasurable w (volume.restrict K) →
      AEMeasurable (fun v => ∫⁻ x, w x ∂sliceMeasure f K v) radialPlane ∧
      (∀ᵐ v ∂radialPlane, AEMeasurable w (sliceMeasure f K v)) ∧
      ∀ S : Set (ℝ × ℝ), MeasurableSet S →
        (∫⁻ v in S, ∫⁻ x, w x ∂sliceMeasure f K v ∂radialPlane) =
        ∫⁻ x in pairMap f ⁻¹' S, w x * ENNReal.ofReal ‖minors (D x)‖ ∂volume.restrict K

namespace Trefoil
def threeSphere : Set (ℂ × ℂ) := {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1}
end Trefoil

namespace SphereCoords
abbrev Pair := ℂ × ℂ
end SphereCoords

section Coordinates
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Parametrization and local left inverse smooth at the specified points. -/
def CoordinatesAt (f : E → F) (x : E) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∃ g : F → E, ContDiffAt ℝ ∞ g (f x) ∧ ∀ᶠ y in 𝓝 x, g (f y) = y
end Coordinates

open Trefoil (threeSphere)
open SphereCoords (Pair)

/-- A diffeomorphism of the sphere. Both ambient functions are smooth at
each point of the sphere. -/
structure SphereChange where
  f : Pair → Pair
  g : Pair → Pair
  maps : MapsTo f threeSphere threeSphere
  back : MapsTo g threeSphere threeSphere
  left : LeftInvOn g f threeSphere
  right : LeftInvOn f g threeSphere
  smooth : ∀ x ∈ threeSphere, ContDiffAt ℝ ∞ f x
  smoothInv : ∀ x ∈ threeSphere, ContDiffAt ℝ ∞ g x

/-- Embedding conditions on K, applied below to a closed three-ball.
The parametrization is injective on K and has the local coordinate
property throughout a neighbourhood of K. -/
def sphereCell (K : Set (Space 3)) (φ : Space 3 → Pair) : Prop :=
  InjOn φ K ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, φ y ∈ threeSphere ∧ CoordinatesAt φ y

/-- R. S. Palais, Extending diffeomorphisms (1960), Corollary 2, for
the three-sphere. The sphere admits an orientation reversing reflection.
The ball of positive radius may be translated and rescaled. Smooth maps of the sphere can
be extended to an ambient neighbourhood by radial projection. -/
def Published.palais : Prop :=
  ∀ (a : Space 3) (r : ℝ), 0 < r → ∀ φ ψ,
    sphereCell (closedBall a r) φ → sphereCell (closedBall a r) ψ →
      ∃ D : SphereChange, EqOn (D.f ∘ φ) ψ (closedBall a r)

/-- Theorem 1.1, given Ball existence, degree, vector coarea and Palais.
Assume W1–W3, p > 3, 2 < q ≤ p and 1/(q−2) ≤ s < p/(p−2). The conclusion
covers every admissible deformation of energy at most the attained minimum plus one. -/
theorem theorem_1_1 (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) : mainTarget := by
  sorry

/-- Theorem 1.2, given Ball existence, degree, vector coarea and Palais.
Assume W1 and W2, p > 3, 1 < q ≤ p and 1 ≤ s < p/(p−2). The same witnesses
give the near-minimum conclusions whenever the hypotheses of Theorem 1.1
hold for this W and s, allowing fresh exponents p and q. -/
theorem theorem_1_2 (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) : lavrentievTarget := by
  sorry

/-- Given Ball existence, degree, vector coarea and Palais, both models
satisfy W1–W3 and rotation invariance for p > 3 and s > 0. With the cofactor
term, Theorem 1.1 applies for q = p and 1/(p−2) ≤ s < p/(p−2). Without it,
the range is p > 3+√5, q = p/2 and 2/(p−4) ≤ s < p/(p−2). Both models give
Theorem 1.2 for 1 ≤ s < p/(p−2). The constitutive conclusions alone require
none of the four inputs, as shown by model_conditions and model_invariance. -/
theorem model_cases (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) (withCof : Bool) (p s : ℝ) (hp : 3 < p) (hs : 0 < s) :
    W1 (modelEnergy withCof p s) ∧
    W2 (modelEnergy withCof p s) p (if withCof then p else p/2) s ∧
    W3 (modelEnergy withCof p s) s ∧
    (∀ A L R : Mat 3, L.transpose * L = 1 → L.det = 1 → R.transpose * R = 1 → R.det = 1 →
      modelEnergy withCof p s (L * A * R) = modelEnergy withCof p s A) ∧
    ((if withCof then 3 else 3 + √5) < p →
      (if withCof then 1/(p-2) else 2/(p-4)) < p/(p-2) ∧
      ((if withCof then 1/(p-2) else 2/(p-4)) ≤ s → s < p/(p-2) →
        mainStatement (modelEnergy withCof p s))) ∧
    (1 ≤ s → s < p/(p-2) → lavrentievStatement (modelEnergy withCof p s) s) := by
  sorry

end Elastic

end
