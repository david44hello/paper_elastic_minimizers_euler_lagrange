-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.VectorCoarea
public import Elastic.Coercivity

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

/-- Morrey's inequality gives a common modulus on a fixed closed ball
for p > 3 and a common finite bound on the Lᵖ norm of the gradients. -/
def uniformModulus : Prop :=
  ∀ p : ℝ, 3 < p → ∀ R : ℝ, 0 < R → ∀ M : ℝ≥0∞, M < ⊤ →
    ∀ a : ℝ, 0 < a → ∃ κ : ℝ, 0 < κ ∧
      ∀ Y, globalField p Y → gradientEnergy (closedBall 0 R) p Y ≤ M →
        ∀ x ∈ closedBall (0 : Space 3) R, ∀ w ∈ closedBall (0 : Space 3) R,
          dist x w < κ → dist (Y.val x) (Y.val w) < a

/-- The geometric data constructed in Sections 4 and 5.
Q contains the compact part of the construction. The small-gap
witnesses include the smooth body, the prescribed trace and exterior
injectivity, but no properties of low-energy competitors. -/
def referenceFamily (p : ℝ) (W : Density 3) : Prop :=
  ∃ (Y₀ : Field 3) (g : Space 3 → Space 3) (R : ℝ), 0 < R ∧
    let Q := closedBall (0 : Space 3) R
    globalField p Y₀ ∧ (∀ x ∉ Q, Y₀.val x = x) ∧ energy Q W Y₀ < ∞ ∧
    discsInside Q ∧ tubeInverse Y₀.val g ∧ MapsTo g coreCircle Q ∧
    ContinuousOn g tubeRegion ∧ longitudeCondition g ∧
    ∀ ε : ℝ, 0 < ε → ∃ e : ℝ, ∃ U V h, 0 < e ∧ e < ε ∧
      body U h ∧ U ⊆ Q ∧ cuts V e ∧ U = Y₀.val ⁻¹' V ∧
      EqOn Y₀.val h (frontier U) ∧ InjOn Y₀.val Uᶜ ∧ sobolev U 1 Y₀

/-- The weak gradient gluing identity proved in the pasting argument. -/
def pastingIdentity : Prop :=
  ∀ p, 3 < p → ∀ Y₀, globalField p Y₀ → ∀ U, IsOpen U → Bornology.IsBounded U →
    sobolev U 1 Y₀ → ∀ y : Field 3, ContinuousOn y.val (closure U) → sobolev U 1 y →
    EqOn y.val Y₀.val (frontier U) → weakGradient univ (paste U y Y₀)

variable {p q s : ℝ} {U Q : Set (Space 3)} {h : Space 3 → Space 3} {y Y₀ : Field 3}
  {W : Density 3}

theorem globalField.jacMeas (h : globalField p Y₀) :
    AEMeasurable (volumeJac Y₀) volume := by
  have hc : Continuous (fun A : Mat 3 => A.det) := continuous_id.matrix_det
  exact (hc.comp_aestronglyMeasurable h.2.2.1).aemeasurable.ennreal_ofReal

theorem paste_meas (ho : IsOpen U) (hy : sobolev U 1 y) (hg : globalField p Y₀) :
    AEStronglyMeasurable (paste U y Y₀).grad volume := by
  classical
  have hf := hy.2.1.aestronglyMeasurable
  have h₀ := hg.2.2.1
  refine ⟨U.piecewise (hf.mk _) (h₀.mk _),
    hf.stronglyMeasurable_mk.piecewise ho.measurableSet h₀.stronglyMeasurable_mk, ?_⟩
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hf.ae_eq_mk, h₀.ae_eq_mk] with x hx hx'
  by_cases hu : x ∈ U
  · rw [piecewise_eq_of_mem _ _ _ hu, ← (paste_inside U y Y₀).2 hu]
    exact hx hu
  · rw [piecewise_eq_of_notMem _ _ _ hu, (paste_outside U y Y₀).2 hu]
    exact hx'

theorem paste_gradientEnergy (ho : IsOpen U) (hU : U ⊆ Q) :
    gradientEnergy Q p (paste U y Y₀) ≤ gradientEnergy U p y + gradientEnergy Q p Y₀ :=
  paste_integral (F := fun A => ENNReal.ofReal (‖A‖ ^ p)) ho hU

theorem global_paste (hp : 3 < p) (hglue : pastingIdentity) (h₀ : globalField p Y₀)
    (h₀' : sobolev U 1 Y₀) (hb : body U h) (htrace : EqOn Y₀.val h (frontier U))
    (hw : W1 W) (hy : admissible U h W y) (hE : gradientEnergy U p y < ∞) :
    globalField p (paste U y Y₀) := by
  refine ⟨paste_continuous hy h₀.1 htrace,
    hglue p hp Y₀ h₀ U hb.1 hb.2.1 h₀' y hy.1 hy.2.2.1 (hy.2.1.trans htrace.symm),
    paste_meas hb.1 hy.2.2.1 h₀,?_,paste_positive hb.1 hw hy h₀.2.2.2.2⟩
  intro K hK
  have hKK := hK.union hb.2.1.isCompact_closure
  have hu : U ⊆ K ∪ closure U := subset_closure.trans subset_union_right
  exact lt_of_le_of_lt (lintegral_mono_set (show K ⊆ K ∪ closure U from subset_union_left))
    ((paste_gradientEnergy hb.1 hu).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hE,h₀.2.2.2.1 _ hKK⟩))

end Elastic
