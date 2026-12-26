-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.DiscGeometry

@[expose] public section
noncomputable section
open Set Metric
namespace Elastic

theorem IsCircularArc.translate {S : Set (Space 2)} {c : Space 2} {a : ℝ} {p q : Space 2}
    (h : IsCircularArc S c a p q) (d : Space 2) :
    IsCircularArc ((fun z => z+d) '' S) (c+d) a (p+d) (q+d) := by
  obtain ⟨hpq,u,φ,hu,hφ,hπ,hi,he,hl,hr⟩ := h
  have heq : circleMap (c+d) a u = (fun z => z+d) ∘ circleMap c a u := by
    ext1 t
    simp only [Function.comp_apply,circleMap]
    abel
  refine ⟨fun e => hpq (add_right_cancel e),u,φ,hu,hφ,hπ,?_,?_,?_,?_⟩
  · intro x hx y hy e
    rw [heq] at e
    exact hi hx hy (add_right_cancel e)
  · rw [heq,image_comp,he]
  · rw [heq,Function.comp_apply,hl]
  · rw [heq,Function.comp_apply,hr]

/-- Lemma 6.2 for any centre. The nonempty and irredundant traces suffice,
even without the cover hypothesis. -/
theorem lemma_6_2_any {ι : Type*} (d : Space 2) {r : ℝ} (hr : 0 < r)
    (x : ι → Space 2) (a : ι → ℝ)
    (hpos : ∀ i, 0 < a i) (hsmall : ∀ i, a i < r / 10)
    (hne : ∀ i, (closedBall d r ∩ ball (x i) (a i)).Nonempty)
    (hirr : ∀ i j, i ≠ j →
      ¬ (closedBall d r ∩ ball (x i) (a i) ⊆ closedBall d r ∩ ball (x j) (a j))) :
    let D := closedBall d r
    let C := fun i => D ∩ sphere (x i) (a i)
    (∀ i, (C i = sphere (x i) (a i)) ∨
      ∃ p q, ({p,q} : Set (Space 2)) = sphere d r ∩ sphere (x i) (a i) ∧
        IsCircularArc (C i) (x i) (a i) p q) ∧
    (∀ j k, (C j ∩ closedBall (x k) (a k)).Nonempty → (C j ∩ C k).Nonempty) ∧
    (∀ k, (sphere d r ∩ closedBall (x k) (a k)).Nonempty →
      ((∃ p ∈ C k, sphere d r ∩ closedBall (x k) (a k) = {p}) ∨
        ∃ p ∈ C k, ∃ q ∈ C k,
          ({p,q} : Set (Space 2)) = sphere d r ∩ sphere (x k) (a k) ∧
          IsCircularArc (sphere d r ∩ closedBall (x k) (a k)) d r p q)) := by
  let T := fun z : Space 2 => z+d
  let X := fun i => x i - d
  have ht : Function.Injective T := fun _ _ e => add_right_cancel e
  have hsur : Function.Surjective T := fun z => ⟨z-d,sub_add_cancel z d⟩
  have hD : T '' closedBall 0 r = closedBall d r := by
    conv_rhs => rw [← image_preimage_eq (closedBall d r) hsur]
    congr 1
    ext z
    simp [T,mem_closedBall,dist_eq_norm]
  have hS : T '' sphere 0 r = sphere d r := by
    conv_rhs => rw [← image_preimage_eq (sphere d r) hsur]
    congr 1
    ext z
    simp [T]
  have hd (i : ι) (z : Space 2) : dist (T z) (x i) = dist z (X i) := by
    rw [dist_eq_norm,dist_eq_norm,show T z - x i = z - X i by unfold T X; abel]
  have hB (i : ι) : T '' ball (X i) (a i) = ball (x i) (a i) := by
    refine (congrArg (fun S => T '' S) ?_).trans (image_preimage_eq _ hsur)
    ext z
    simp only [mem_preimage,mem_ball,hd]
  have hK (i : ι) : T '' closedBall (X i) (a i) = closedBall (x i) (a i) := by
    refine (congrArg (fun S => T '' S) ?_).trans (image_preimage_eq _ hsur)
    ext z
    simp only [mem_preimage,mem_closedBall,hd]
  have hA (i : ι) : T '' sphere (X i) (a i) = sphere (x i) (a i) := by
    refine (congrArg (fun S => T '' S) ?_).trans (image_preimage_eq _ hsur)
    ext z
    simp only [mem_preimage,mem_sphere,hd]
  have hi (U V : Set (Space 2)) : T '' (U ∩ V) = T '' U ∩ T '' V := image_inter ht
  have hn (i : ι) : (closedBall (0 : Space 2) r ∩ ball (X i) (a i)).Nonempty := by
    rw [← image_nonempty (f := T),hi,hD,hB]
    exact hne _
  have hir (i j : ι) (hij : i ≠ j) (hij' : closedBall (0 : Space 2) r ∩ ball (X i) (a i) ⊆
      closedBall 0 r ∩ ball (X j) (a j)) : False := by
    have ht' := image_mono (f := T) hij'
    rw [hi,hi,hD,hB,hB] at ht'
    exact hirr i j hij ht'
  obtain ⟨h₁,h₂,h₃⟩ := lemma_6_2 hr X a hpos hsmall hn hir
  intro D C
  have hC (i : ι) : T '' (closedBall 0 r ∩ sphere (X i) (a i)) = C i := by rw [hi,hD,hA]
  have hp (i : ι) {p q : Space 2} (h : ({p,q} : Set (Space 2)) = sphere 0 r ∩ sphere (X i) (a i)) :
      ({p+d,q+d} : Set (Space 2)) = sphere d r ∩ sphere (x i) (a i) := by
    have hh := congrArg (fun S => T '' S) h
    simp only [image_insert_eq,image_singleton,hi,hS,hA] at hh
    exact hh
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases (h₁ i).2.2.2 with ⟨_,he⟩ | ⟨p,q,he,ha⟩
    · left
      change closedBall 0 r ∩ sphere (X i) (a i) = sphere (X i) (a i) at he
      rw [← hC,he,hA]
    · refine Or.inr ⟨_,_,hp i he,?_⟩
      have hh := ha.translate d
      change IsCircularArc (T '' _) (X i + d) _ _ _ at hh
      rwa [hC,show X i + d = x i from sub_add_cancel _ _] at hh
  · intro j k h
    by_cases hne' : j = k
    · subst k
      rw [inter_self]
      exact h.mono inter_subset_left
    rw [← hC,← hC,← hi,image_nonempty]
    apply h₂ j k hne'
    rwa [← image_nonempty (f := T),hi,hC,hK]
  · intro k h
    rw [← hS,← hK,← hi,image_nonempty] at h
    have hm (z : Space 2) (hz : z ∈ closedBall (0 : Space 2) r ∩ sphere (X k) (a k)) :
        z+d ∈ C k := by rw [← hC]; exact mem_image_of_mem T hz
    rcases (h₃ k h).2.2 with ⟨p,hp',he⟩ | ⟨p,hp',q,hq',he,ha⟩
    · refine Or.inl ⟨_,hm _ hp',?_⟩
      rw [← hS,← hK,← hi,he,image_singleton]
    · refine Or.inr ⟨_,hm _ hp',_,hm _ hq',hp k he,?_⟩
      have hh := ha.translate d
      change IsCircularArc (T '' _) ((0 : Space 2) + d) _ _ _ at hh
      rwa [hi,hS,hK,zero_add] at hh

end Elastic
