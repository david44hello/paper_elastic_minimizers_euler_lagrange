-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.RootCover
public import Elastic.TrefoilSmooth

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

namespace Trefoil

/-- On the affine curve the relation u² = (1-v)(v²+v+1)
allows simultaneous roots with product u. The factors never vanish
together. A contraction lifts from its constant end. -/
theorem puncture_contraction_lift
    (h : (punctureLoop (δ := 1/2) (by norm_num) (by norm_num)).Nullhomotopic) :
    ∃ (v b : unitInterval × Circle → ℂ) (v₁ b₁ : ℂ),
      Continuous v ∧ Continuous b ∧
      (∀ z, v (0,z) = -((z:ℂ)/(1/2:ℂ))^2) ∧
      (∀ z, v (1,z) = v₁) ∧ (∀ z, b (1,z) = b₁) ∧
      ∀ p, b p ^ 2 = v p ^ 2 + v p + 1 := by
  let A : curve univ → ℂ := fun x => 1 - x.val.2
  let B : curve univ → ℂ := fun x => x.val.2 ^ 2 + x.val.2 + 1
  let D : curve univ → ℂ := fun x => x.val.1
  have he : ∀ x, D x ^ 2 = A x * B x := by
    intro x
    have hh : x.val.1 ^ 2 + x.val.2 ^ 3 = 1 := x.2.1
    unfold A B D
    linear_combination hh
  have hn : ∀ x, A x ≠ 0 ∨ B x ≠ 0 := by
    intro x
    by_cases h₀ : A x = 0
    · right
      have h₁ : x.val.2 = 1 := (sub_eq_zero.mp h₀).symm
      norm_num [B,h₁]
    · exact Or.inl h₀
  obtain ⟨F,b,x₁,b₁,hzero,hone,hbone,hsq⟩ :=
    RootCover.contract_lift (a := A) (b := B) (d := D) (by unfold A; fun_prop)
      (by unfold B; fun_prop) (by unfold D; fun_prop) he hn h
  refine ⟨fun p => (F p).val.2,b,x₁.val.2,b₁,by fun_prop,b.continuous,?_,?_,hbone,hsq⟩
  · intro z
    dsimp only
    rw [hzero,punctureLoop_apply]
    norm_num
  · intro z
    exact congrArg (fun x : curve univ => x.val.2) (hone z)

end Trefoil
end Elastic
