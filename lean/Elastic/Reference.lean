-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Coverage
public import Elastic.ConnectedTarget

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal Matrix.Norms.Frobenius
namespace Elastic
open Trefoil (threeSphere)
open SphereCoords (Pair)

namespace Model
variable {b : ℝ} (M : Model b)

theorem complement_connected (pal : Published.palais) : IsPreconnected M.Zᶜ := by
  let U := {y : Pair | y ∈ threeSphere ∧ y.1 ≠ 0 ∧ y ≠ M.T.D.pole}
  let H := M.S.proj ∘ M.E.pick M.J
  have hc : ContinuousOn H U := by
    have hp := (M.E.pick_cont M.J pal).mono
      (show U ⊆ {y ∈ threeSphere | y.1 ≠ 0} from fun _ h => ⟨h.1,h.2.1⟩)
    exact fun y hy => (M.S.proj_smooth (M.E.pick_spec M.J hy.1).1
      (M.pick_ne hy.1 hy.2.2)).continuousAt.comp_continuousWithinAt (hp y hy)
  have he : M.Zᶜ = H '' U := by
    ext x
    constructor
    · intro hx
      refine ⟨M.F (M.S.incl x),⟨M.F_mem (M.S.incl_mem x),hx,M.F_incl_ne x⟩,?_⟩
      have e := M.E.pick_eq M.J (M.S.incl_mem x) (y := M.F (M.S.incl x)) hx rfl
      exact (congrArg M.S.proj e).trans (M.S.proj_incl _)
    · rintro ⟨y,hy,rfl⟩
      change (M.F (M.S.incl (M.S.proj (M.E.pick M.J y)))).1 ≠ 0
      rw [M.S.incl_proj (M.E.pick_spec M.J hy.1).1 (M.pick_ne hy.1 hy.2.2),F,
        (M.E.pick_spec M.J hy.1).2]
      exact hy.2.1
  rw [he]
  exact (connected_target _ M.T.D.pole_mem M.T.pole_ne).image _ hc

theorem Z_compact : IsCompact M.Z := by
  obtain ⟨R,h⟩ := M.exists_patch
  exact h.compact

theorem fixed_compact : ∃ K, IsCompact K ∧ ∀ x ∉ K, M.Y x = x := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp M.fixed
  exact ⟨K,hK,fun _ hx => h hx⟩

theorem fixed_ball : ∃ R, ∀ x ∉ closedBall (0:Space 3) R, M.Y x = x := by
  obtain ⟨K,hK,h⟩ := M.fixed_compact
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  exact ⟨R,fun x hx => h _ (fun h => hx (hR h))⟩

theorem orientation (pal : Published.palais) : ∀ x ∈ M.Zᶜ, 0 < (jac M.Y x).det := by
  obtain ⟨K,hK,h⟩ := M.fixed_compact
  obtain ⟨x,hx,he⟩ := exists_eventuallyEq_id (hK.union M.Z_compact)
    (g := M.Y) (fun z hz => h z (fun hk => hz (.inl hk)))
  exact det_jac_pos_of_eventuallyEq_id M.Z_closed.isOpen_compl (M.complement_connected pal)
    (fun _ hz => M.Y_coordinates hz) ⟨x,fun h => hx (.inr h),he⟩

theorem energy_bound (pal : Published.palais) {p s : ℝ} (hp : 3 < p) (hs : 0 < s)
    (hb : 0 < b) (hb' : b < 1) (hpb : p*(1-b)<1) (hsb : s*(2*b-1)<1) :
    volume M.Z = 0 ∧ globalField p (smoothField M.Y) ∧
      (∀ Q : Set (Space 3), IsCompact Q →
        ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (jac M.Y x)) < ∞) ∧
      ∀ (Q : Set (Space 3)) (W : Density 3) (q : ℝ), IsCompact Q → W1 W → W2 W p q s →
        energy Q W (smoothField M.Y) < ∞ := by
  obtain ⟨R,h⟩ := M.exists_patch
  obtain ⟨R',hf⟩ := M.fixed_ball
  have hv : IsOpen {x | ContDiffAt ℝ 1 M.tgt x} := by
    exact isOpen_iff_mem_nhds.mpr fun x hx =>
      (show ContDiffAt ℝ 1 M.tgt x from hx).eventually (by simp)
  have hy : ContDiffOn ℝ 1 M.Y M.Zᶜ :=
    fun _ hx => ((M.Y_coordinates hx).1.of_le (by simp)).contDiffWithinAt
  obtain ⟨h₁,h₂,-⟩ := h.source_bounds
  refine global_energy_of_exponent hp hs hb hb' hpb hsb
    (show R ∈ Ioc (0:ℝ) 1 from ⟨h.pos,(h.small.trans M.E.R_lt).le⟩)
    M.continuous ⟨0,R',hf⟩ hy (M.orientation pal) M.extension h.front h.near h₁ h₂ hv ?_
    (fun _ hx => (show ContDiffAt ℝ 1 M.tgt _ from hx).contDiffWithinAt) ?_ (fun _ hx => h.formula hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.target_coord hx).1.of_le one_le_smooth
  · rintro _ ⟨x,hx,rfl⟩
    exact (h.target_coord hx).det_jac_ne_zero

end Model

/-- The reference map of Section 4, including the non-filling condition on
all horizontal circles in the band and the integrability of all three terms. -/
theorem reference_map (pal : Published.palais) {p s : ℝ} (hp : 3 < p) (hs : 0 < s)
    (hs' : s < p/(p-2)) :
    ∃ b : ℝ, ∃ M : Model b, IsCompact M.Z ∧ volume M.Z = 0 ∧
      globalField p (smoothField M.Y) ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, M.Y x = x) ∧
      InjOn M.Y M.Zᶜ ∧ (∀ x ∈ M.Zᶜ, CoordinatesAt M.Y x ∧ 0 < (jac M.Y x).det) ∧
      tubeInverse M.Y M.g ∧ ContinuousOn M.g tubeRegion ∧ longitudeCondition M.g ∧
      (∀ Q : Set (Space 3), IsCompact Q →
        ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (jac M.Y x)) < ∞) ∧
      ∀ (Q : Set (Space 3)) (W : Density 3) (q : ℝ), IsCompact Q → W1 W → W2 W p q s →
        energy Q W (smoothField M.Y) < ∞ := by
  obtain ⟨b,hb,hb',hpb,hsb,-⟩ := sector_global_energy hp hs hs'
  obtain ⟨M⟩ := Model.exists_model pal (lt_trans (by norm_num) hb) hb'
  obtain ⟨hZ,hg,he,hW⟩ := M.energy_bound pal hp hs (by linarith) hb' hpb hsb
  exact ⟨b,M,M.Z_compact,hZ,hg,M.fixed_compact,M.injOn,
    fun x hx => ⟨M.Y_coordinates hx,M.orientation pal x hx⟩, M.tube_inv,M.g_cont,M.longitude,he,hW⟩

end Elastic
