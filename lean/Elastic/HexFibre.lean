-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.FlatEnd
public import Elastic.VoronoiFibre

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Equianharmonic

open Trefoil (scale phase dilate)
open InsideOut (annulus outerEdge)

abbrev lattice : AddSubgroup ℂ := periods.lattice.toAddSubgroup

instance discrete_lattice : DiscreteTopology lattice :=
  inferInstanceAs (DiscreteTopology periods.lattice)

theorem lattice_nontrivial : lattice ≠ ⊥ := by
  have h : (1 : ℂ) ∈ lattice := mem_lattice.mpr ⟨1,0,by simp⟩
  intro e
  rw [e] at h
  exact one_ne_zero h

theorem lattice_invariant : ∀ z ∈ lattice, hexRoot * z ∈ lattice := fun _ hz => root_mul_mem hz

theorem shortest_exists : ∃ v, IsShortest lattice v := exists_isShortest lattice lattice_nontrivial

/-- A smoothly modified triangular torus coordinate. The forward change is
given by the local formula near zero and is fixed outside the inscribed disc. -/
structure FlatChart where
  c : ℂ
  d : ℂ
  v : ℂ
  norm : Normalization c d
  shortest : IsShortest lattice v
  H : ℂ → ℂ
  G : ℂ → ℂ
  inv : Function.LeftInverse G H
  rev : Function.RightInverse G H
  smooth : ContDiff ℝ ∞ H
  smoothInv : ContDiff ℝ ∞ G
  local_eq : H =ᶠ[𝓝 0] straight c d
  fixed : ∀ z, ‖v‖ / 2 ≤ ‖z‖ → H z = z
  rotate : ∀ z, H (root*z) = root*H z

namespace FlatChart

variable (A : FlatChart) {z w : ℂ}

def cell := voronoi lattice

theorem mem_cell (z : ℂ) : z ∈ cell ↔ ‖z‖ ≤ hexRadius A.v z.arg :=
  VoronoiFibre.mem_voronoi_iff A.shortest lattice_invariant z

theorem inradius (θ : ℝ) : ‖A.v‖/2 ≤ hexRadius A.v θ :=
  half_norm_le_hexRadius A.shortest.2.1 θ

theorem H_zero : A.H 0 = 0 := A.local_eq.eq_of_nhds.trans (straight_zero _ _)

theorem G_zero : A.G 0 = 0 := by conv_lhs => rw [← A.H_zero, A.inv]

theorem G_rotate (z : ℂ) : A.G (root*z) = root*A.G z := by
  apply A.inv.injective
  rw [A.rotate, A.rev, A.rev]

theorem G_fixed (hz : ‖A.v‖/2 ≤ ‖z‖) : A.G z = z := by
  simpa only [A.fixed z hz] using A.inv z

theorem H_cell (hz : z ∈ cell) : A.H z ∈ cell := by
  by_cases hb : ‖A.v‖/2 ≤ ‖A.H z‖
  · have eq : z = A.H z := (A.inv z).symm.trans (A.G_fixed hb)
    exact eq ▸ hz
  · exact (A.mem_cell _).mpr ((not_le.mp hb).le.trans (A.inradius _))

theorem G_cell (hz : z ∈ cell) : A.G z ∈ cell := by
  by_cases hb : ‖A.v‖/2 ≤ ‖A.G z‖
  · have eq : z = A.G z := (A.rev z).symm.trans (A.fixed _ hb)
    exact eq ▸ hz
  · exact (A.mem_cell _).mpr ((not_le.mp hb).le.trans (A.inradius _))

theorem notMem_lattice (hz : z ∈ cell) (hne : z ≠ 0) : z ∉ periods.lattice := by
  intro hm
  have hle : ‖z‖ ≤ ‖z-z‖ := hz z hm
  simp [hne] at hle

theorem G_notMem (hz : z ∈ cell) (hne : z ≠ 0) : A.G z ∉ periods.lattice :=
  notMem_lattice (A.G_cell hz) (fun he => hne (A.rev.injective (he.trans A.G_zero.symm)))

def param (z : ℂ) := chart A.c A.d (A.G z)
def height (z : ℂ) := scale (A.param z) ^ 6
def point (z : ℂ) := dilate (scale (A.param z)) (A.param z)

theorem param_eq_one (hz : z ∈ cell) (hne : z ≠ 0) : Trefoil.poly (A.param z) = 1 :=
  poly_chart A.norm (A.G_notMem hz hne)

theorem param_ne (hz : z ∈ cell) (hne : z ≠ 0) : A.param z ≠ 0 :=
  Trefoil.ne_zero_of_poly (by rw [A.param_eq_one hz hne]; exact one_ne_zero)

theorem scale_pos (hz : z ∈ cell) (hne : z ≠ 0) : 0 < scale (A.param z) :=
  (Trefoil.scale_spec (A.param_ne hz hne)).1

theorem param_smooth (hz : z ∈ cell) (hne : z ≠ 0) : ContDiffAt ℝ ∞ A.param z :=
  ((analyticOnNhd_chart A.c A.d (A.G z) (A.G_notMem hz hne)).contDiffAt.restrict_scalars ℝ).comp
    z A.smoothInv.contDiffAt

theorem height_cont (hz : z ∈ cell) (hne : z ≠ 0) : ContinuousAt A.height z :=
  ((Trefoil.continuousAt_scale (A.param_ne hz hne)).comp (A.param_smooth hz hne).continuousAt).pow 6

theorem point_smooth (hz : z ∈ cell) (hne : z ≠ 0) : ContDiffAt ℝ ∞ A.point z :=
  Trefoil.contDiff_dilate.contDiffAt.comp z
    (((Trefoil.contDiffAt_scale (A.param_ne hz hne)).comp z (A.param_smooth hz hne)).prodMk
      (A.param_smooth hz hne))

theorem point_eq (hz : z ∈ cell) (hne : z ≠ 0) :
    Trefoil.poly (A.point z) = (A.height z : ℂ) :=
  Trefoil.poly_dilate_scale (J := univ) ⟨A.param_eq_one hz hne,mem_univ _⟩

theorem param_rotation (z : ℂ) : A.param (root*z) = Trefoil.monodromy (A.param z) := by
  rw [param,A.G_rotate,chart_root_mul]; rfl

theorem point_rotation (hz : z ∈ cell) (hne : z ≠ 0) :
    A.point (root*z) = Trefoil.monodromy (A.point z) := by
  have hx := A.param_ne hz hne
  have hy : Trefoil.monodromy (A.param z) ≠ 0 := Trefoil.ne_zero_of_poly (by
    rw [Trefoil.poly_monodromy,A.param_eq_one hz hne]; exact one_ne_zero)
  have he : scale (Trefoil.monodromy (A.param z)) = scale (A.param z) := by
    refine Trefoil.scale_eq hy (Trefoil.scale_spec hx).1 ?_
    simpa only [Trefoil.sqNorm,Trefoil.monodromy,norm_mul,Complex.norm_exp_ofReal_mul_I,
      norm_neg,one_mul] using (Trefoil.scale_spec hx).2
  unfold point
  rw [A.param_rotation,he,Trefoil.monodromy_dilate]

theorem near_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ cell, z ≠ 0 → ‖z‖ < δ →
    A.height z = (‖z‖ * baseScale A.c A.d)^6 ∧
    z * phase (A.point z) = (‖z‖ : ℂ) * basePhase A.c A.d := by
  have ht := A.smoothInv.continuous.tendsto 0
  rw [A.G_zero] at ht
  obtain ⟨δ,hδ,hr⟩ := Metric.eventually_nhds_iff_ball.mp
    (ht.eventually (A.local_eq.and (regular_good A.norm)))
  refine ⟨δ,hδ,fun z hz hn hb => ?_⟩
  obtain ⟨he,hu,hv⟩ := hr z (mem_ball_zero_iff.mpr hb)
  have h₁ := norm_straight A.norm (A.G_notMem hz hn) hu hv
  have h₂ := phase_straight A.norm (A.G_notMem hz hn) hu hv
  rw [← he,A.rev] at h₁ h₂
  unfold height param point
  rw [h₁,phase_dilate (A.scale_pos hz hn)]
  exact ⟨rfl,h₂⟩

theorem compact_cell (A : FlatChart) : IsCompact cell := by
  have hc : IsClosed cell := by
    rw [cell, VoronoiFibre.voronoi_eq_hexagon A.shortest lattice_invariant]
    exact isClosed_hexagon _
  refine (isCompact_closedBall (0:ℂ) (‖A.v‖ / √3)).of_isClosed_subset hc ?_
  intro z hz
  exact mem_closedBall_zero_iff.mpr (((A.mem_cell z).mp hz).trans
    (hexRadius_le A.shortest.2.1 z.arg))

theorem far_min {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ cell, δ ≤ ‖z‖ → m ≤ A.height z := by
  let K := cell \ ball (0:ℂ) δ
  have hc : IsCompact K := A.compact_cell.diff isOpen_ball
  have hn (z : ℂ) (hz : z ∈ K) : z ≠ 0 := fun h => hz.2 (by rw [h]; exact mem_ball_self hδ)
  have hf : ContinuousOn A.height K := fun z hz =>
    (A.height_cont hz.1 (hn z hz)).continuousWithinAt
  by_cases he : K.Nonempty
  · obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn he hf
    exact ⟨A.height z, pow_pos (A.scale_pos hz.1 (hn _ hz)) _,
      fun _ hx hd => hm ⟨hx,fun hh => hd.not_gt (mem_ball_zero_iff.mp hh)⟩⟩
  · exact ⟨1,one_pos,fun x hx hd =>
      False.elim (he ⟨x,hx,fun hh => hd.not_gt (mem_ball_zero_iff.mp hh)⟩)⟩

theorem cell_onto {y : ℂ × ℂ} (hy : Trefoil.poly y = 1) :
    ∃ z ∈ cell, z ≠ 0 ∧ A.param z = y := by
  obtain ⟨t,ht,et⟩ := chart_onto A.norm hy
  obtain ⟨l,hl,hc⟩ := exists_sub_mem_voronoi lattice t
  refine ⟨A.H (t-l),A.H_cell hc,fun e => ht ?_,?_⟩
  · have htl := sub_eq_zero.mp (A.inv.injective (e.trans A.H_zero.symm))
    rw [htl]; exact hl
  · unfold param
    rw [A.inv, ← chart_add_mem A.c A.d (t-l) (show l ∈ periods.lattice from hl),
      sub_add_cancel,et]

theorem eq_or_edge (hz : z ∈ cell) (hn : z ≠ 0) (hw : w ∈ cell) (hm : w ≠ 0)
    (he : A.param z = A.param w) :
    z = w ∨ z ∈ outerEdge (hexRadius A.v) ∧ w ∈ outerEdge (hexRadius A.v) := by
  by_cases heq : z = w
  · exact .inl heq
  have hp := (chart_eq_iff A.norm (A.G_notMem hw hm) (A.G_notMem hz hn)).mp he.symm
  obtain ⟨hz',hw'⟩ := VoronoiFibre.mem_outerEdge_of_sub_mem A.shortest lattice_invariant
    (A.G_cell hz) (A.G_cell hw) (proj_eq_proj.mp hp) (fun e => heq (A.rev.injective e))
  have aux {x : ℂ} (hx : A.G x ∈ outerEdge (hexRadius A.v)) : x ∈ outerEdge (hexRadius A.v) := by
    have hb : ‖A.v‖/2 ≤ ‖A.G x‖ := (A.inradius _).trans_eq (Eq.symm hx)
    exact ((A.fixed _ hb).symm.trans (A.rev x)) ▸ hx
  exact .inr ⟨aux hz',aux hw'⟩

end FlatChart
end Elastic.Equianharmonic
