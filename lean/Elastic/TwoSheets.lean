-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Mathlib

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- For a continuous projection with Hausdorff total space, two continuous
disjoint exhaustive sections over an open neighbourhood give an evenly covered point. -/
theorem two_sheets {E B : Type*} [TopologicalSpace E] [T2Space E] [TopologicalSpace B]
    {p : E → B} (hp : Continuous p) {b : B} {U : Set B} (hu : IsOpen U) (hb : b ∈ U)
    (s t : U → E) (hs : Continuous s) (ht : Continuous t)
    (hps : ∀ x, p (s x) = x.val) (hpt : ∀ x, p (t x) = x.val)
    (hsep : ∀ x, s x ≠ t x)
    (hall : ∀ x : U, ∀ y, p y = x.val → y = s x ∨ y = t x) :
    IsEvenlyCovered p b Bool := by
  classical
  let base : (p ⁻¹' U) → U := fun y => ⟨p y.val,y.2⟩
  have hbase : Continuous base := (hp.comp continuous_subtypeVal).subtype_mk _
  let tag : (p ⁻¹' U) → Bool := fun y => if y.val = s (base y) then false else true
  have htag : Continuous tag := by
    rw [continuous_iff_continuousAt]
    intro y
    rcases hall (base y) y.val rfl with h | h
    · have hn : y.val ≠ t (base y) := h ▸ hsep _
      have hne : ∀ᶠ z in 𝓝 y, z.val ≠ t (base z) :=
        (isClosed_eq continuous_subtypeVal (ht.comp hbase)).isOpen_compl.mem_nhds hn
      have hev : tag =ᶠ[𝓝 y] fun _ => false := by
        filter_upwards [hne] with z hz
        exact ite_eq_left ((hall (base z) z.val rfl).resolve_right hz)
      exact continuousAt_const.congr hev.symm
    · have hn : y.val ≠ s (base y) := h ▸ (hsep _).symm
      have hne : ∀ᶠ z in 𝓝 y, z.val ≠ s (base z) :=
        (isClosed_eq continuous_subtypeVal (hs.comp hbase)).isOpen_compl.mem_nhds hn
      have hev : tag =ᶠ[𝓝 y] fun _ => true := by
        filter_upwards [hne] with z hz
        exact ite_eq_right hz
      exact continuousAt_const.congr hev.symm
  let pick : U × Bool → E := fun x => if x.2 = false then s x.1 else t x.1
  have hpick : Continuous pick := by
    rw [continuous_iff_continuousAt]
    intro x
    have he : ∀ᶠ y in 𝓝 x, y.2 = x.2 :=
      continuous_snd.continuousAt.eventually (isOpen_discrete _ |>.mem_nhds
        (mem_singleton x.2))
    by_cases hx : x.2 = false
    · apply (hs.comp continuous_fst).continuousAt.congr
      filter_upwards [he] with y hy
      exact (ite_eq_left (hy.trans hx)).symm
    · apply (ht.comp continuous_fst).continuousAt.congr
      filter_upwards [he] with y hy
      exact (ite_eq_right (hy ▸ hx : y.2 ≠ false)).symm
  have hpp (x : U × Bool) : p (pick x) = x.1.val := by
    unfold pick
    split
    · exact hps _
    · exact hpt _
  let lift : U × Bool → (p ⁻¹' U) := fun x => ⟨pick x, show p (pick x) ∈ U by
    rw [hpp]; exact x.1.2⟩
  have hbl (x : U × Bool) : base (lift x) = x.1 := Subtype.ext (hpp x)
  let H : (p ⁻¹' U) ≃ₜ U × Bool :=
    { toFun := fun y => (base y,tag y)
      invFun := lift
      left_inv := by
        intro y
        apply Subtype.ext
        change pick (base y, tag y) = y.val
        rcases hall (base y) y.val rfl with h | h
        · simp only [pick,tag,ite_eq_left h,ite_true]; exact h.symm
        · have hn : y.val ≠ s (base y) := h.trans_ne (hsep _).symm
          simp only [pick,tag,ite_eq_right hn, Bool.true_eq_false, ite_false]
          exact h.symm
      right_inv := by
        rintro ⟨x,b⟩
        refine Prod.ext (hbl _) ?_
        change tag (lift (x,b)) = b
        unfold tag
        rw [hbl]
        cases b <;> simp [lift,pick,(hsep x).symm]
      continuous_toFun := hbase.prodMk htag
      continuous_invFun := hpick.subtype_mk _ }
  exact ⟨inferInstance, U, hb, hu, hu.preimage hp, H, fun _ => rfl⟩

end Elastic
