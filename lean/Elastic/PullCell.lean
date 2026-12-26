-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.BallComplement

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open SphereCoords (Pair)
open Trefoil (threeSphere)

namespace SphereChange

def between (A B D : SphereChange) (x : Space 3) := B.proj (D.f (A.incl x))

variable {A B D : SphereChange}

theorem avoids_pole (he : D.f A.pole = B.pole) (x : Space 3) :
    D.f (A.incl x) ≠ B.pole :=
  fun h => A.incl_ne x (D.inj (A.incl_mem x) A.pole_mem (h.trans he.symm))

theorem smooth_between (he : D.f A.pole = B.pole) : ContDiff ℝ ∞ (between A B D) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hd := (D.smooth _ (A.incl_mem x)).comp x A.incl_smooth.contDiffAt
  exact (B.proj_smooth (D.maps (A.incl_mem x)) (avoids_pole he x)).comp x
    (f := D.f ∘ A.incl) hd

theorem inv_between (he : D.f A.pole = B.pole) :
    Function.LeftInverse (between B A D.symm) (between A B D) := by
  intro x
  change A.proj (D.g (B.incl (B.proj (D.f (A.incl x))))) = x
  rw [B.incl_proj (D.maps (A.incl_mem x)) (avoids_pole he x),D.left (A.incl_mem x),A.proj_incl]

end SphereChange

/-- The removed cell in the target. The pole is interior and the entire
cell avoids the core of the target solid torus. -/
structure Cap (T : TargetFrame) (c : Space 3 → Pair) : Prop where
  cell : sphereCell (closedBall 0 1) c
  inside : T.D.pole ∈ c '' ball 0 1
  regular : ∀ z ∈ closedBall 0 1, (c z).1 ≠ 0

namespace Model
variable {b : ℝ} (M : Model b)

def pull (c : Space 3 → Pair) (z : Space 3) := M.E.pick M.J (c z)

def domain (c : Space 3 → Pair) := leftover M.S (M.pull c)

variable {c : Space 3 → Pair} (h : Cap M.T c)
include h

theorem pull_mem {z : Space 3} (hz : z ∈ closedBall 0 1) :
    M.pull c z ∈ threeSphere ∧ M.F (M.pull c z) = c z :=
  M.E.pick_spec M.J (h.cell.mem hz)

theorem pull_pole {z : Space 3} (hz : z ∈ closedBall 0 1) (he : c z = M.T.D.pole) :
    M.pull c z = M.S.pole := by
  apply M.E.pick_eq M.J M.S.pole_mem (h.regular z hz)
  exact M.pole.trans he.symm

theorem pull_cell (pal : Published.palais) : sphereCell (closedBall 0 1) (M.pull c) := by
  constructor
  · intro x hx y hy e
    exact h.cell.1 hx hy (((M.pull_mem h hx).2.symm.trans (congrArg M.F e)).trans
      (M.pull_mem h hy).2)
  · intro x hx
    have hn := (h.cell.coord hx).1.continuousAt.fst.eventually_ne (h.regular x hx)
    filter_upwards [hn,(h.cell.2 x hx).eventually_nhds] with y hy hc
    obtain ⟨hm,hc'⟩ := hc.self_of_nhds
    obtain ⟨D,hD⟩ := M.E.pick_local M.J pal hm hy
    have ht : Tendsto c (𝓝 y) (𝓝[threeSphere] (c y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hc'.1.continuousAt,hc.mono fun _ hz => hz.1⟩
    have he : (D.f ∘ c) =ᶠ[𝓝 y] M.pull c := ht.eventually hD
    have hd := (D.regular hm).comp hc' (hc.mono fun _ hz => hz.1)
    obtain ⟨h₁,g,hg,hg'⟩ := hd
    refine ⟨(M.E.pick_spec M.J hm).1,h₁.congr_of_eventuallyEq he.symm,g,?_,?_⟩
    · rwa [← he.self_of_nhds]
    · filter_upwards [he,hg'] with t ht he'
      rwa [← ht]

theorem pull_inside : M.S.pole ∈ M.pull c '' ball 0 1 := by
  obtain ⟨z,hz,he⟩ := h.inside
  exact ⟨z,hz,M.pull_pole h (ball_subset_closedBall hz) he⟩

theorem domain_eq : M.domain c = M.Y ⁻¹' leftover M.T.D c := by
  ext x
  change M.S.incl x ∉ M.pull c '' closedBall 0 1 ↔ M.T.D.incl (M.Y x) ∉ c '' closedBall 0 1
  rw [M.incl_Y]
  apply not_congr
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,(M.pull_mem h hz).2.symm.trans (congrArg M.F he)⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,M.E.pick_eq M.J (M.S.incl_mem x) (h.regular _ hz) he.symm⟩

theorem exterior_regular : (M.domain c)ᶜ ⊆ M.Zᶜ := by
  intro x hx
  rw [M.domain_eq h] at hx
  have hm : M.T.D.incl (M.Y x) ∈ c '' closedBall 0 1 := not_not.mp hx
  obtain ⟨z,hz,he⟩ := hm
  change (M.F (M.S.incl x)).1 ≠ 0
  rw [← M.incl_Y,← he]
  exact h.regular _ hz

theorem boundary_data (pal : Published.palais) :
    ∃ g, body (M.domain c) g ∧ EqOn M.Y g (frontier (M.domain c)) ∧
      g '' closure (M.domain c) = closure (leftover M.T.D c) := by
  have hp := M.pull_cell h pal
  obtain ⟨hb,-⟩ := sphereCell.complement pal M.S hp (M.pull_inside h)
  obtain ⟨D,hD⟩ := pal 0 1 one_pos _ _ hp h.cell
  have he : D.f M.S.pole = M.T.D.pole := by
    obtain ⟨z,hz,he⟩ := h.inside
    have hz' := ball_subset_closedBall hz
    exact (congrArg D.f (M.pull_pole h hz' he).symm).trans ((hD hz').trans he)
  let g := SphereChange.between M.S M.T.D D
  have hg : ContDiff ℝ ∞ g := SphereChange.smooth_between he
  have hi : D.symm.f M.T.D.pole = M.S.pole :=
    (congrArg D.g he.symm).trans (D.left M.S.pole_mem)
  have hl := SphereChange.smooth_between hi
  have hinv := SphereChange.inv_between he
  have heq : EqOn M.Y g (M.domain c)ᶜ := by
    intro x hx
    have hx' : M.S.incl x ∈ M.pull c '' closedBall 0 1 := not_not.mp hx
    obtain ⟨z,hz,eq⟩ := hx'
    change M.T.D.proj (M.F (M.S.incl x)) = M.T.D.proj (D.f (M.S.incl x))
    rw [← eq,(M.pull_mem h hz).2]
    exact congrArg M.T.D.proj (hD hz).symm
  obtain ⟨K,hK,hfix⟩ := M.fixed_compact
  have hbound : Bornology.IsBounded (M.domain c) := hb.2.1
  have hc : ∃ Q, IsCompact Q ∧ ∀ x ∉ Q, g x = x :=
    ⟨_,hK.union hbound.isCompact_closure,fun x hx =>
      (heq (fun hu => hx (.inr (subset_closure hu)))).symm.trans (hfix _ (fun hk => hx (.inl hk)))⟩
  let j := SphereChange.between M.T.D M.S D.symm
  have hj : Function.LeftInverse g j := SphereChange.inv_between hi
  have hf : MapsTo g (M.domain c) (leftover M.T.D c) := by
    intro x hx
    by_contra hn
    have hz : M.g (g x) ∈ (M.domain c)ᶜ := by
      rw [M.domain_eq h]
      exact fun hmem => hn (by rw [← M.Y_g (g x)]; exact hmem)
    have hh : M.g (g x) = x := hinv.injective ((heq hz).symm.trans (M.Y_g _))
    exact hz (hh.symm ▸ hx)
  have hb' : MapsTo j (leftover M.T.D c) (M.domain c) := by
    intro z hz
    by_contra hn
    apply hn
    rw [M.domain_eq h,mem_preimage,heq hn,hj z]
    exact hz
  have himg : g '' closure (M.domain c) = closure (leftover M.T.D c) :=
    subset_antisymm (hf.closure hg.continuous).image_subset
      (fun z hz => ⟨j z,hb'.closure hl.continuous hz,hj z⟩)
  refine ⟨g,⟨hb.1,hb.2.1,hb.2.2,smoothIso_of_leftInverse hg hl hinv _,
    fun x _ => det_jac_pos_of_compact hg hl hinv hc x⟩,heq.mono ?_,himg⟩
  have ho : IsOpen (M.domain c) := hb.1
  rw [ho.frontier_eq]
  exact sdiff_subset_compl _ _

end Model
end Elastic
