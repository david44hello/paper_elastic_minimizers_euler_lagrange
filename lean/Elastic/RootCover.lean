-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.TwoSheets

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

/-- Normalize by `a x` near a nonzero value, so the principal square root
is applied to a function taking the value one at x. -/
theorem local_sqrt {B : Type*} [TopologicalSpace B] {a : B → ℂ}
    (ha : Continuous a) {x : B} (hx : a x ≠ 0) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ s : U → ℂ, Continuous s ∧
      ∀ y : U, s y ≠ 0 ∧ s y ^ 2 = a y := by
  let U := (fun y => a y / a x) ⁻¹' Complex.slitPlane
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage (ha.div_const _)
  have hxU : x ∈ U := by
    change a x / a x ∈ Complex.slitPlane
    rw [div_self hx]
    exact Complex.one_mem_slitPlane
  let root := fun z : ℂ => z ^ ((2:ℂ)⁻¹)
  have hs (z : ℂ) : root z ^ 2 = z := by
    simp [root]
  let s := fun y : U => root (a x) * root (a y / a x)
  refine ⟨U,hU,hxU,s,?_,?_⟩
  · refine continuous_const.mul (continuous_iff_continuousAt.mpr ?_)
    intro y
    have hh : ContinuousAt (fun u : U => a u / a x) y :=
      ((ha.comp continuous_subtypeVal).div_const (a x)).continuousAt
    exact (continuousAt_cpow_const (b := (2:ℂ)⁻¹)
      (show a y / a x ∈ Complex.slitPlane from y.2)).comp
        (f := fun u : U => a u / a x) hh
  intro y
  have he : s y ^ 2 = a y := by
    rw [show s y = _ from rfl, mul_pow, hs, hs, mul_div_cancel₀ _ hx]
  refine ⟨?_,he⟩
  intro h
  have hy : a y / a x ≠ 0 := Complex.slitPlane_ne_zero y.2
  rw [h, zero_pow (by decide : (2:ℕ) ≠ 0)] at he
  exact hy (by rw [← he, zero_div])

namespace RootCover

def Pair (a b d : ℂ) (w : ℂ × ℂ) : Prop :=
  w.1 ^ 2 = a ∧ w.2 ^ 2 = b ∧ w.1 * w.2 = d

theorem paired_neg {a b d : ℂ} {w : ℂ × ℂ} (hw : Pair a b d w) : Pair a b d (-w) := by
  simpa [Pair] using hw

theorem unique_left {a b d : ℂ} {w v : ℂ × ℂ} (ha : a ≠ 0)
    (hw : Pair a b d w) (hv : Pair a b d v) : w = v ∨ w = -v := by
  have h0 : w.1 ≠ 0 := fun he => ha (by rw [← hw.1, he]; simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hw.1.trans hv.1.symm) with h|h
  · left
    exact Prod.ext h (mul_left_cancel₀ h0 (hw.2.2.trans (by rw [h,hv.2.2])))
  · right
    refine Prod.ext h (mul_left_cancel₀ h0 (hw.2.2.trans ?_))
    simp [h,hv.2.2]

theorem paired_swap {a b d : ℂ} {w : ℂ × ℂ} (hw : Pair a b d w) :
    Pair b a d w.swap :=
  ⟨hw.2.1,hw.1,(mul_comm _ _).trans hw.2.2⟩

theorem unique_sign {a b d : ℂ} {w v : ℂ × ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hw : Pair a b d w) (hv : Pair a b d v) : w = v ∨ w = -v := by
  rcases hab with ha | hb
  · exact unique_left ha hw hv
  · rcases unique_left hb (paired_swap hw) (paired_swap hv) with h|h
    · left; exact Prod.swap_injective h
    · right; exact Prod.swap_injective h

variable {B : Type*} [TopologicalSpace B] {a b d : B → ℂ}

theorem left_section (ha : Continuous a) (hd : Continuous d)
    (he : ∀ x, d x ^ 2 = a x * b x) {x : B} (hx : a x ≠ 0) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ w : U → ℂ × ℂ, Continuous w ∧
      ∀ y : U, Pair (a y) (b y) (d y) (w y) := by
  obtain ⟨U,hU,hxU,s,hs,hs'⟩ := local_sqrt ha hx
  refine ⟨U,hU,hxU,fun y => (s y,d y / s y),
    hs.prodMk ((hd.comp continuous_subtypeVal).div hs (fun y => (hs' y).1)),?_⟩
  intro y
  obtain ⟨hne,hsq⟩ := hs' y
  refine ⟨hsq,?_,mul_div_cancel₀ _ hne⟩
  change (d y / s y) ^ 2 = b y
  rw [div_pow, he, ← hsq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hne)]

theorem local_section (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (he : ∀ x, d x ^ 2 = a x * b x) {x : B} (hx : a x ≠ 0 ∨ b x ≠ 0) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∃ w : U → ℂ × ℂ, Continuous w ∧
      ∀ y : U, Pair (a y) (b y) (d y) (w y) := by
  rcases hx with hx | hx
  · exact left_section ha hd he hx
  obtain ⟨U,hU,hxU,w,hw,hw'⟩ := left_section hb hd
    (b := a) (fun x => (he x).trans (mul_comm _ _)) hx
  exact ⟨U,hU,hxU,fun y => (w y).swap, continuous_swap.comp hw,fun y => paired_swap (hw' y)⟩

def total (a b d : B → ℂ) := {p : B × ℂ × ℂ | Pair (a p.1) (b p.1) (d p.1) p.2}

def project (a b d : B → ℂ) : total a b d → B := fun p => p.val.1

theorem separated {a b d : ℂ} {w : ℂ × ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hw : Pair a b d w) : w ≠ -w := by
  intro eq
  have hx : w.1 = -w.1 := congrArg Prod.fst eq
  have hy : w.2 = -w.2 := congrArg Prod.snd eq
  have h0 : w.1 = 0 := by linear_combination (norm := ring) hx / 2
  have h1 : w.2 = 0 := by linear_combination (norm := ring) hy / 2
  rcases hab with ha | hb
  · apply ha; rw [← hw.1,h0]; norm_num
  · apply hb; rw [← hw.2.1,h1]; norm_num

/-- The simultaneous roots remain an unbranched cover when either
factor vanishes, since the other coordinate determines the sign. -/
theorem covering [T2Space B] (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (he : ∀ x, d x ^ 2 = a x * b x) (hne : ∀ x, a x ≠ 0 ∨ b x ≠ 0) :
    IsCoveringMap (project a b d) := by
  intro x
  obtain ⟨U,hU,hx,w,hw,hw'⟩ := local_section ha hb hd he (hne x)
  let s : U → total a b d := fun y => ⟨(y.val, w y), hw' y⟩
  let t : U → total a b d := fun y => ⟨(y.val, -w y), paired_neg (hw' y)⟩
  have hs : Continuous s := (continuous_subtypeVal.prodMk hw).subtype_mk _
  have ht : Continuous t := (continuous_subtypeVal.prodMk hw.neg).subtype_mk _
  have hp : Continuous (project a b d) := continuous_fst.comp continuous_subtypeVal
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Bool)
  refine two_sheets hp hU hx s t hs ht (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro y hh
    exact separated (hne y) (hw' y) (congrArg (fun r : total a b d => r.val.2) hh)
  · rintro ⟨v,hv⟩ ⟨⟨u,r⟩,hr⟩ h
    change u = v at h
    subst u
    rcases unique_sign (hne v) hr (hw' ⟨v,hv⟩) with eq|eq
    · left; exact Subtype.ext (Prod.ext rfl eq)
    · right; exact Subtype.ext (Prod.ext rfl eq)

/-- Lift a contraction by starting at its constant end, so that the
second root along the resulting homotopy is constant there. -/
theorem contract_lift [T2Space B] (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    (he : ∀ x, d x ^ 2 = a x * b x) (hne : ∀ x, a x ≠ 0 ∨ b x ≠ 0)
    {X : Type*} [TopologicalSpace X] {g : C(X,B)} (hg : g.Nullhomotopic) :
    ∃ (F : C(unitInterval × X, B)) (s : C(unitInterval × X, ℂ)) (x₀ : B) (s₀ : ℂ),
      (∀ x, F (0,x) = g x) ∧ (∀ x, F (1,x) = x₀) ∧ (∀ x, s (1,x) = s₀) ∧
        ∀ p, s p ^ 2 = b (F p) := by
  obtain ⟨x₀,hg'⟩ := hg
  obtain ⟨H⟩ := hg'.symm
  obtain ⟨U,_,hx,w,_,hw⟩ := local_section ha hb hd he (hne x₀)
  let start : total a b d := ⟨(x₀,w ⟨x₀,hx⟩),hw ⟨x₀,hx⟩⟩
  let f := ContinuousMap.const X start
  have h0 : ∀ x, H.toContinuousMap (0,x) = project a b d (f x) := H.apply_zero
  have hc := covering ha hb hd he hne
  let L := hc.liftHomotopy H.toContinuousMap f h0
  have hL (p) : project a b d (L p) = H p :=
    congrFun (hc.liftHomotopy_lifts _ _ h0) p
  have hL0 (x) : L (0,x) = start := hc.liftHomotopy_zero _ _ h0 x
  let rev : C(unitInterval × X, unitInterval × X) :=
    ⟨fun p => (unitInterval.symm p.1,p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  let s : C(unitInterval × X, ℂ) := ⟨fun p => (L (rev p)).val.2.2, by fun_prop⟩
  refine ⟨H.toContinuousMap.comp rev, s, x₀, start.val.2.2, ?_, ?_, ?_, ?_⟩
  · intro x
    change H (unitInterval.symm 0, x) = g x
    rw [unitInterval.symm_zero, H.apply_one]
  · intro x
    change H (unitInterval.symm 1, x) = x₀
    rw [unitInterval.symm_one, H.apply_zero]
    rfl
  · intro x
    change (L (unitInterval.symm 1,x)).val.2.2 = _
    rw [unitInterval.symm_one, hL0]
  · intro p
    change (L (rev p)).val.2.2 ^ 2 = b (H (rev p))
    rw [← hL]
    exact (L (rev p)).property.2.1

end RootCover
end Elastic
