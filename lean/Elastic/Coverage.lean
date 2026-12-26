-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Physical
public import Elastic.Orientation

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Model
open Trefoil (threeSphere poly region)
open SphereCoords (dir)
variable {b : ℝ} {M : Model b} {R : ℝ}

namespace Patch
variable (h : M.Patch R)
include h

theorem front : M.Z = M.srcChart '' chartSlice R := by
  ext x
  constructor
  · intro hx
    obtain ⟨θ,hθ,t,ht,he⟩ := M.E.preimage_zero M.J (M.S.incl_mem x) hx
    refine ⟨!₂[0,θ,t],⟨⟨⟨le_rfl,h.pos.le⟩,hθ,ht⟩,rfl⟩,?_⟩
    change M.S.proj (M.E.source 0 θ t) = x
    rw [he,M.S.proj_incl]
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    change (M.E.collapse M.J (M.S.incl (M.srcChart y))).1 = 0
    rw [h.incl_source hy,hy',M.E.collapse_zero]

theorem compact : IsCompact M.Z := by
  rw [h.front]
  exact (isCompact_chartSlice R).image_of_continuousOn
    (h.source_bounds.2.2.1.mono fun _ hx => hx.1)

theorem small_disk {x : Space 3} (he : M.S.incl x ∈ region (Ici M.E.ε))
    (hd : ‖M.E.disk ⟨_,he⟩‖ < M.E.k R) : x ∈ M.srcChart '' chartBox R := by
  obtain ⟨ρ,hρ,θ,hθ,t,ht,eq⟩ := M.E.exists_source ⟨_,he⟩
  have heq : (⟨_,M.E.source_mem hρ θ t⟩ : region (Ici M.E.ε)) = ⟨_,he⟩ := Subtype.ext eq
  have hh := M.E.source_disk hρ θ t
  rw [heq] at hh
  have hle : ρ ≤ R := le_of_not_gt fun hlt =>
    (M.E.radial.strictMonoOn ⟨h.pos.le,h.small.le⟩ hρ hlt).not_ge (hh.symm.trans_le hd.le)
  refine ⟨!₂[ρ,θ,t],⟨⟨hρ.1,hle⟩,hθ,ht⟩,?_⟩
  change M.S.proj (M.E.source ρ θ t) = x
  rw [show M.E.source ρ θ t = M.S.incl x from eq,M.S.proj_incl]

theorem near : M.srcChart '' chartBox R ∈ 𝓝ˢ M.Z := by
  apply mem_nhdsSet_iff_forall.mpr
  intro x hx
  have hz := M.incl_mem_region hx
  have he : M.S.incl x ∈ region (Ici M.E.ε) :=
    ⟨M.S.incl_mem _,norm_pos_iff.mp (M.E.pos.trans hz),hz.le⟩
  have hd : M.E.disk ⟨_,he⟩ = 0 := by
    have hh : (M.E.collapse M.J (M.S.incl x)).1 = 0 := hx
    rw [Exterior.collapse,dite_eq_left he] at hh
    exact (M.E.pack_zero M.J).mp hh
  have hc : Continuous M.E.disk := continuous_const.mul
    (continuous_subtypeVal.comp M.E.Y.continuous.fst)
  have hlt : ‖M.E.disk ⟨_,he⟩‖ < M.E.k R := by
    rw [hd,norm_zero]; exact M.E.k_pos ⟨h.pos,h.small.le⟩
  obtain ⟨U,ho,hs⟩ := isOpen_induced_iff.mp
    (isOpen_lt hc.norm (continuous_const (y := M.E.k R)))
  have hm : M.S.incl x ∈ U := by
    change (⟨_,he⟩ : region (Ici M.E.ε)) ∈ (Subtype.val ⁻¹' U)
    rw [hs]; exact hlt
  have hf := (Trefoil.continuous_poly.comp M.S.incl_smooth.continuous).norm
  filter_upwards [(M.S.incl_smooth.continuous.tendsto x).eventually (ho.eventually_mem hm),
    (hf.tendsto x).eventually (lt_mem_nhds hz)] with y hy hy'
  have he' : M.S.incl y ∈ region (Ici M.E.ε) :=
    ⟨M.S.incl_mem _,norm_pos_iff.mp (M.E.pos.trans hy'),le_of_lt hy'⟩
  apply h.small_disk he'
  have hy'' : (⟨_,he'⟩ : region (Ici M.E.ε)) ∈ (Subtype.val ⁻¹' U) := hy
  rw [hs] at hy''
  exact hy''

end Patch

variable (M)

def traceExtension (x : Space 3) :=
  M.T.D.proj (0, dir (poly (M.S.incl x)))

theorem extension : ∃ (g : Space 3 → Space 3) (N : Set (Space 3)), IsOpen N ∧ M.Z ⊆ N ∧
    ContDiffOn ℝ 1 g N ∧ EqOn M.Y g M.Z := by
  let N := {x | poly (M.S.incl x) ≠ 0}
  have hn : M.Z ⊆ N := fun x hx => norm_pos_iff.mp (M.E.pos.trans (M.incl_mem_region hx))
  refine ⟨M.traceExtension,N,isOpen_ne_fun (Trefoil.continuous_poly.comp M.S.incl_smooth.continuous)
    continuous_const,hn,?_,?_⟩
  · intro x hx
    have hp : poly (M.S.incl x) ≠ 0 := hx
    have hs : ((0,dir (poly (M.S.incl x))) : SphereCoords.Pair) ∈ threeSphere := by
      simp [Trefoil.threeSphere,SphereCoords.dir_norm hp]
    have he : ((0,dir (poly (M.S.incl x))) : SphereCoords.Pair) ≠ M.T.D.pole :=
      fun e => M.T.pole_ne (congrArg Prod.fst e.symm)
    have hd := (SphereCoords.dir_smooth hp).comp x
      (Trefoil.contDiff_poly.comp M.S.incl_smooth).contDiffAt
    have hc : ContDiffAt ℝ ∞ M.traceExtension x :=
      ContDiffAt.comp x (M.T.D.proj_smooth hs he) (contDiffAt_const.prodMk hd)
    exact (hc.of_le (by simp)).contDiffWithinAt
  · intro x hx
    have hlt := M.incl_mem_region hx
    have he : M.S.incl x ∈ region (Ici M.E.ε) :=
      ⟨M.S.incl_mem _,norm_pos_iff.mp (M.E.pos.trans hlt),hlt.le⟩
    let q : region (Ici M.E.ε) := ⟨_,he⟩
    have hd : M.E.disk q = 0 := by
      have hh : (M.E.collapse M.J (M.S.incl x)).1 = 0 := hx
      rw [Exterior.collapse,dite_eq_left he] at hh
      exact (M.E.pack_zero M.J).mp hh
    have eq : M.E.circle q = dir (poly (M.S.incl x)) :=
      congrArg Subtype.val (M.E.isFibreMap.descent_snd q)
    change M.T.D.proj (M.E.collapse M.J q) = _
    rw [M.E.at_exterior M.J q,Exterior.outside,hd,M.E.pack_at_zero _ (M.E.norm_circle q),eq]
    rfl

end Elastic.Model
