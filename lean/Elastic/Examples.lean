-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Main
public import Elastic.ModelGrowth
public import Elastic.ModelStress
public import Elastic.Isotropy

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Frobenius
namespace Elastic

/-- The two model densities satisfy all three constitutive conditions. -/
theorem model_conditions (withCof : Bool) (p s : ℝ) (hp : 3 < p) (hs : 0 < s) :
    W1 (modelEnergy withCof p s) ∧
    W2 (modelEnergy withCof p s) p (if withCof then p else p/2) s ∧
    W3 (modelEnergy withCof p s) s := by
  obtain ⟨h₁,h₂⟩ := modelEnergy_W1_W2 withCof p s hp hs
  exact ⟨h₁,h₂,model_W3 withCof p s hp hs⟩

theorem second_model_range {p : ℝ} (hp : 3 + √5 < p) :
    2 < p/2 ∧ 1/(p/2-2) = 2/(p-4) ∧ 2/(p-4) < p/(p-2) := by
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h₀ : 2 < √5 := by nlinarith [Real.sqrt_nonneg 5]
  have h₁ : 0 < p - 4 := by linarith
  have h₂ : 0 < p - 2 := by linarith
  refine ⟨by linarith,?_,(div_lt_div_iff₀ h₁ h₂).mpr ?_⟩
  · rw [show p/2-2 = (p-4)/2 by ring]
    field_simp
  · nlinarith [sq_lt_sq₀ (Real.sqrt_nonneg 5) (show 0 ≤ p-3 by linarith) |>.mpr
      (show √5 < p-3 by linarith)]

/-- The two model applications of Theorem 1.1. For the density without
cofactors the exponent range is nonempty when p exceeds 3 plus the square
root of 5. Both examples are invariant under rotations on either side. -/
theorem model_main (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    (palais : Published.palais) (withCof : Bool) (p s : ℝ)
    (hp : (if withCof then 3 else 3 + √5) < p)
    (hs : (if withCof then 1/(p-2) else 2/(p-4)) ≤ s) (hs' : s < p/(p-2)) :
    W1 (modelEnergy withCof p s) ∧
    W2 (modelEnergy withCof p s) p (if withCof then p else p/2) s ∧
    W3 (modelEnergy withCof p s) s ∧
    (∀ A L R : Mat 3, L.transpose * L = 1 → L.det = 1 → R.transpose * R = 1 → R.det = 1 →
      modelEnergy withCof p s (L * A * R) = modelEnergy withCof p s A) ∧
    mainStatement (modelEnergy withCof p s) := by
  let q := if withCof then p else p/2
  have h : 3 < p ∧ 2 < q ∧ q ≤ p ∧ 1/(q-2) ≤ s := by
    unfold q
    cases withCof <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hp hs ⊢
    · obtain ⟨hq,he,-⟩ := second_model_range hp
      exact ⟨by linarith [Real.sqrt_nonneg 5],hq,by linarith,he.trans_le hs⟩
    · exact ⟨hp,by linarith,le_rfl,hs⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hs₀ : 0 < s := (one_div_pos.mpr (sub_pos.mpr h₂)).trans_le h₄
  obtain ⟨hw,hg,hd⟩ := model_conditions withCof p s h₁ hs₀
  exact ⟨hw,hg,hd,model_invariance withCof p s,
    theorem_1_1 ball degree coarea palais p q s h₁ h₂ h₃ h₄ hs' _ hw hg hd⟩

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
  obtain ⟨hw,hg,hd⟩ := model_conditions withCof p s hp hs
  refine ⟨hw,hg,hd,model_invariance withCof p s,fun hp' => ⟨?_,?_⟩,?_⟩
  · cases withCof
    · exact (second_model_range hp').2.2
    · exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · intro hs₀ hs'
    exact (model_main ball degree coarea palais withCof p s hp' hs₀ hs').2.2.2.2
  · intro h₁ h₂
    exact theorem_1_2 ball degree coarea palais p (if withCof then p else p/2) s hp
      (by split <;> linarith) (by split <;> linarith) h₁ h₂ _ hw hg

end Elastic
