-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Euclidean
public import Elastic.LocalBounds

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open SphereCoords (Pair)
open Trefoil (threeSphere)

def planarTime (x : Space 3) : ℂ × ℝ := ((x 0:ℂ)+(x 1:ℂ)*Complex.I,x 2)

theorem planarTime_coords (x : Space 3) : CoordinatesAt planarTime x := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space 3 => x i) :=
    (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).contDiff
  refine ⟨((show ContDiff ℝ ∞ planarTime from
    ((Complex.ofRealCLM.contDiff.comp (hc 0)).add
      ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)).prodMk (hc 2))).contDiffAt,
    fun q => !₂[q.1.re,q.1.im,q.2],?_,Eventually.of_forall fun y => ?_⟩
  · refine contDiffAt_euclidean.mpr fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst
    · exact contDiffAt_snd
  · ext i
    fin_cases i <;> simp [planarTime]

theorem planarTime_sector (b : ℝ) (x : Space 3) :
    planarTime (sectorMap b x) = ((x 0 ^ b:ℝ)*cis (-x 1),x 2) := by
  apply Prod.ext
  · change (((x 0 ^ b) * Real.cos (x 1) : ℝ):ℂ) +
      ((-(x 0 ^ b * Real.sin (x 1)) : ℝ):ℂ)*Complex.I = _
    simp only [cis,Complex.exp_mul_I,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_mul,Complex.ofReal_sin,Complex.ofReal_cos]
    ring
  · rfl

namespace Model

variable {b : ℝ} (M : Model b)

def src := M.S.proj ∘ M.E.A.plate
def srcChart := M.src ∘ sectorParam M.E.r
def tgt := M.T.D.proj ∘ M.E.target M.J ∘ planarTime

theorem srcChart_apply (x : Space 3) :
    M.srcChart x = M.S.proj (M.E.source (x 0) (x 1) (x 2)) := rfl

theorem incl_mem_region {x : Space 3} (hx : x ∈ M.Z) :
    M.E.ε < ‖Trefoil.poly (M.S.incl x)‖ := by
  by_contra! h
  have hh : (M.E.collapse M.J (M.S.incl x)).1 = 0 := hx
  rw [M.E.at_tube M.J ⟨M.S.incl_mem x,h.trans M.E.ε_lt.le⟩] at hh
  exact (M.E.inside_coords ⟨M.S.incl_mem x,h.trans M.E.tube_size.le⟩).1 hh

theorem avoid : ∃ R, 0 < R ∧ R < M.E.R ∧ R < 1 ∧
    (∀ ρ ∈ Icc 0 R, M.E.k ρ = ρ ^ b) ∧
    ∀ ρ ∈ Icc 0 R, ∀ θ t, M.E.source ρ θ t ≠ M.S.pole := by
  obtain ⟨r,hr,hr',-,he⟩ := M.E.near_zero
  have hu := hr'.trans M.E.R_half
  by_cases hp : M.S.pole ∈ Trefoil.region (Ici M.E.ε)
  · let p : Trefoil.region (Ici M.E.ε) := ⟨M.S.pole,hp⟩
    obtain ⟨s,hs,θ,_,t,_,h₀⟩ := M.E.exists_source p
    have hs₀ : 0 < s := hs.1.lt_of_ne (by
      rintro rfl
      apply M.T.pole_ne
      rw [← M.pole,← (show M.E.source 0 θ t = M.S.pole from h₀),M.E.collapse_zero]
      )
    let R := min r (s/2)
    have h₁ : 0 < R := lt_min hr (half_pos hs₀)
    have h₂ : R ≤ r := min_le_left _ _
    have h₃ : R < s := (min_le_right _ _).trans_lt (half_lt_self hs₀)
    refine ⟨R,h₁,h₂.trans_lt hu,h₂.trans_lt (hu.trans M.E.R_lt),
      fun ρ hρ => he ρ ⟨hρ.1,hρ.2.trans h₂⟩,?_⟩
    intro ρ hρ a u e
    have hy : ρ ∈ Icc 0 M.E.R := ⟨hρ.1,hρ.2.trans (h₂.trans hu.le)⟩
    have i₁ : (⟨_,M.E.source_mem hs θ t⟩ : Trefoil.region (Ici M.E.ε)) = p := Subtype.ext h₀
    have i₂ : (⟨_,M.E.source_mem hy a u⟩ : Trefoil.region (Ici M.E.ε)) = p := Subtype.ext e
    have e₁ := M.E.source_disk hs θ t
    have e₂ := M.E.source_disk hy a u
    rw [i₁] at e₁
    rw [i₂] at e₂
    exact (M.E.radial.strictMonoOn hy hs (hρ.2.trans_lt h₃)).ne (e₂.symm.trans e₁)
  · exact ⟨r,hr,hu,hu.trans M.E.R_lt,he,fun ρ hρ θ t e =>
      hp (e ▸ M.E.source_mem ⟨hρ.1,hρ.2.trans hu.le⟩ θ t)⟩

variable {R : ℝ}

structure Patch (M : Model b) (R : ℝ) : Prop where
  pos : 0 < R
  small : R < M.E.R
  power : ∀ ρ ∈ Icc 0 R, M.E.k ρ = ρ ^ b
  avoid : ∀ ρ ∈ Icc 0 R, ∀ θ t, M.E.source ρ θ t ≠ M.S.pole

theorem exists_patch : ∃ R, M.Patch R := by
  obtain ⟨R,h₁,h₂,-,h₃,h₄⟩ := M.avoid
  exact ⟨R,h₁,h₂,h₃,h₄⟩

namespace Patch
variable {M : Model b} (h : M.Patch R) {x : Space 3}
include h

theorem range_mem (hx : x ∈ chartBox R) : x 0 ∈ Icc 0 M.E.R :=
  ⟨hx.1.1,hx.1.2.trans h.small.le⟩

theorem source_coord (hx : x ∈ chartBox R) : CoordinatesAt M.src (sectorParam M.E.r x) := by
  have hz := M.E.profile.polarMap_mem M.E.cut.pos M.E.small (h.range_mem hx) (x 1)
  have hn := M.E.A.G_notMem ((M.E.A.mem_cell _).mpr hz.2) (M.E.cut.ne_zero hz)
  apply M.S.proj_coordinates (M.E.A.plate_coordinates hn (x 2)) _ (h.avoid _ hx.1 _ _)
  filter_upwards [(continuous_fst.tendsto (sectorParam M.E.r x)).eventually
    (M.E.A.near_regular hn)] with y hy
  exact Trefoil.flow_mem_threeSphere.mpr (M.E.A.point_mem hy).1

theorem source_bounds : locallyBilipschitz M.srcChart (chartBox R) ∧
    ContDiffOn ℝ 1 M.srcChart (interior (chartBox R)) ∧
    ContinuousOn M.srcChart (chartBox R) ∧ IsCompact (M.srcChart '' chartBox R) := by
  obtain ⟨L,hL⟩ := M.E.lip
  exact sector_chart_regular ⟨h.pos,h.small.trans M.E.R_lt⟩ M.E.profile hL M.E.smooth
    (fun _ hx => h.source_coord hx)

theorem incl_source (hx : x ∈ chartBox R) :
    M.S.incl (M.srcChart x) = M.E.source (x 0) (x 1) (x 2) :=
  M.S.incl_proj (M.E.source_mem (h.range_mem hx) (x 1) (x 2)).1 (h.avoid _ hx.1 _ _)

theorem target_at (hx : x ∈ chartBox R) :
    M.E.target M.J (planarTime (sectorMap b x)) = M.F (M.S.incl (M.srcChart x)) := by
  rw [h.incl_source hx,planarTime_sector,← h.power _ hx.1,F,M.E.collapse_source _ (h.range_mem hx)]
  rfl

theorem formula (hx : x ∈ chartBox R) : M.Y (M.srcChart x) = M.tgt (sectorMap b x) :=
  congrArg M.T.D.proj (h.target_at hx).symm

theorem target_coord (hx : x ∈ chartBox R) : CoordinatesAt M.tgt (sectorMap b x) := by
  have hn : ‖(planarTime (sectorMap b x)).1‖ < M.E.R := by
    rw [planarTime_sector,← h.power _ hx.1]
    have hρ := h.range_mem hx
    have hlt := (M.E.radial.strictMonoOn hρ ⟨M.E.R_pos.le,le_rfl⟩
      (hx.1.2.trans_lt h.small)).trans_eq M.E.radial.right
    change ‖((M.E.k (x 0):ℂ)*cis (-x 1))‖ < M.E.R
    rw [norm_mul,norm_cis,mul_one,Complex.norm_real,Real.norm_of_nonneg (M.E.radial.nonneg hρ)]
    exact hlt
  apply M.T.D.proj_coordinates ((M.E.target_coordinates M.J hn).comp (planarTime_coords _))
  · have ht := (planarTime_coords (sectorMap b x)).1.continuousAt.fst.norm
    filter_upwards [ht.eventually (gt_mem_nhds hn)] with y hy
    exact M.E.target_mem M.J (q := planarTime y) (le_of_lt hy)
  · rw [Function.comp_apply,h.target_at hx]
    exact M.F_incl_ne _

end Patch
end Model
end Elastic
