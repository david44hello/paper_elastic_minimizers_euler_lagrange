-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module

public import Elastic.Definitions
import Elastic.PunctureWinding

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The function `a z` on the unit circle has no continuous logarithm. -/
theorem no_log_linear (a : ℂ) (m : Circle → ℂ) (hm : Continuous m)
    (hexp : ∀ z : Circle, Complex.exp (m z) = a * (z : ℂ)) : False := by
  let g : ℝ → ℂ := fun θ => m (Circle.exp θ) - θ * Complex.I
  have hg : Continuous g := by
    have h1 : Continuous fun θ : ℝ => m (Circle.exp θ) := hm.comp Circle.exp.continuous
    exact h1.sub (by fun_prop)
  have hval : ∀ θ : ℝ, Complex.exp (g θ) = a := by
    intro θ
    simp only [g]
    rw [Complex.exp_sub, hexp, Circle.coe_exp]
    exact mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)
  have hconst := Complex.isCoveringMap_exp.const_of_comp hg
    (fun a a' => Subtype.ext ((hval a).trans (hval a').symm)) 0 (2 * Real.pi)
  have hper : Circle.exp (2 * Real.pi) = Circle.exp 0 := by
    rw [Circle.exp_two_pi, Circle.exp_zero]
  simp only [g, hper] at hconst
  have him := congrArg Complex.im hconst
  simp at him
  linarith [Real.pi_pos]

/-- Let `f` be continuous and nowhere zero on `U`, and let `u` be a loop in `U` along which `f`
winds once around the origin. Then `U` is not contractible. -/
theorem not_contractible_of_winding {U : Set (Space 3)} {f : Space 3 → ℂ}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∈ U, f x ≠ 0)
    {u : Circle → Space 3} (hu : Continuous u) (huU : ∀ w, u w ∈ U)
    {a : ℂ} (hfu : ∀ w : Circle, f (u w) = a * (w : ℂ)) : ¬ ContractibleSpace U := by
  intro hU
  obtain ⟨p, ⟨H⟩⟩ := id_nullhomotopic U
  let F : unitInterval × Circle → ℂ := fun q => f (H (q.1, ⟨u q.2, huU q.2⟩))
  have hF : Continuous F := by
    have h1 : Continuous fun y : U => f y := continuousOn_iff_continuous_domRestrict.mp hf
    have h2 : Continuous fun q : unitInterval × Circle => H (q.1, ⟨u q.2, huU q.2⟩) := by
      fun_prop
    exact h1.comp h2
  obtain ⟨l, hl, hexp⟩ := exists_log_start F hF (fun q => hf0 _ (Subtype.prop _)) (f p)
    (fun z => by simp [F])
  exact no_log_linear a l hl fun z => by rw [hexp, ← hfu]; simp [F]

/-- A set with such a function and such a loop is not homeomorphic to the open unit ball. -/
theorem not_homeomorph_ball_of_winding {U : Set (Space 3)} {f : Space 3 → ℂ}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∈ U, f x ≠ 0)
    {u : Circle → Space 3} (hu : Continuous u) (huU : ∀ w, u w ∈ U)
    {a : ℂ} (hfu : ∀ w : Circle, f (u w) = a * (w : ℂ)) :
    ¬ Nonempty (U ≃ₜ ball (0 : Space 3) 1) := by
  rintro ⟨e⟩
  have : ContractibleSpace (ball (0 : Space 3) 1) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 one_pos)
  exact not_contractible_of_winding hf hf0 hu huU hfu e.contractibleSpace

/-- The image of the open unit ball under a diffeomorphism of the closed unit ball onto its image
is homeomorphic to the open unit ball. -/
theorem smoothIso.homeomorph_ball {φ : Space 3 → Space 3}
    (hφ : smoothIso (closedBall 0 1) φ) :
    Nonempty (φ '' ball (0 : Space 3) 1 ≃ₜ ball (0 : Space 3) 1) := by
  obtain ⟨g, hg, ⟨V, -, hV, hφV⟩, ⟨V', -, hV', hgV'⟩⟩ := hφ
  have hsub : ball (0 : Space 3) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hleft : LeftInvOn g φ (ball 0 1) := hg.mono hsub
  have hmaps : MapsTo g (φ '' ball 0 1) (ball 0 1) := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hleft hx]
  exact ⟨{
    toFun := hmaps.restrict g _ _
    invFun := (mapsTo_image φ (ball 0 1)).restrict φ _ _
    left_inv := by
      rintro ⟨_, x, hx, rfl⟩
      exact Subtype.ext (congrArg φ (hleft hx))
    right_inv := fun x => Subtype.ext (hleft x.2)
    continuous_toFun :=
      (hgV'.continuousOn.mono ((image_mono hsub).trans hV')).mapsToRestrict hmaps
    continuous_invFun :=
      (hφV.continuousOn.mono (hsub.trans hV)).mapsToRestrict (mapsTo_image φ _) }⟩

/-- A set with such a function and such a loop is not the image of the open unit ball under a
diffeomorphism of the closed unit ball onto its image. -/
theorem not_smooth_ball_of_winding {U : Set (Space 3)} {f : Space 3 → ℂ}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∈ U, f x ≠ 0)
    {u : Circle → Space 3} (hu : Continuous u) (huU : ∀ w, u w ∈ U)
    {a : ℂ} (hfu : ∀ w : Circle, f (u w) = a * (w : ℂ)) :
    ¬ ∃ φ, smoothIso (closedBall 0 1) φ ∧ φ '' ball 0 1 = U ∧
      φ '' closedBall 0 1 = closure U := by
  rintro ⟨φ, hφ, rfl, -⟩
  exact not_homeomorph_ball_of_winding hf hf0 hu huU hfu hφ.homeomorph_ball

/-- A set with such a function and such a loop is not a body, whatever the boundary data. -/
theorem not_body_of_winding {U : Set (Space 3)} {f : Space 3 → ℂ}
    (hf : ContinuousOn f U) (hf0 : ∀ x ∈ U, f x ≠ 0)
    {u : Circle → Space 3} (hu : Continuous u) (huU : ∀ w, u w ∈ U)
    {a : ℂ} (hfu : ∀ w : Circle, f (u w) = a * (w : ℂ)) (h : Space 3 → Space 3) :
    ¬ body U h :=
  fun hb => not_smooth_ball_of_winding hf hf0 hu huU hfu hb.2.2.1

end Elastic
