-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Rotating
public import Elastic.SphereAtlas

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Exterior
open Trefoil SphereCoords InsideOut SphereAtlas

variable {b : ℝ} (E : Exterior b) (J : Interpolation)

theorem on_raw {p : (ℝ × ℝ) × ℝ} (hp : p.1.1 ∈ Icc 0 E.R) :
    E.collapse J (E.raw p) = E.mapped J p := E.collapse_source J hp _ _

theorem regular_raw {p : (ℝ × ℝ) × ℝ} (hp : p.1.1 ∈ Ioo 0 E.R) :
    RegularAt (E.collapse J) (E.raw p) := by
  have ho : ∀ᶠ z in 𝓝 p, z.1.1 ∈ Ioo 0 E.R :=
    (continuous_fst.fst.tendsto p).eventually (isOpen_Ioo.eventually_mem hp)
  exact SphereAtlas.transition (E.raw_coordinates (p := p) ⟨hp.1,hp.2.le⟩)
    (E.mapped_coordinates J hp) (by simp [Module.finrank_prod])
    (ho.mono fun _ h => (E.source_mem ⟨h.1.le,h.2.le⟩ _ _).1)
    (ho.mono fun _ h => E.on_raw J ⟨h.1.le,h.2.le⟩)

theorem regular_tube {x : Pair} (hx : x ∈ threeSphere)
    (ht : ‖poly x‖ < E.A.threshold (2*E.η)) : RegularAt (E.collapse J) x := by
  have ht' : x ∈ tube tubeRadius := ⟨hx,ht.le.trans E.collar_size.le⟩
  have he := E.at_tube J (x := x) ⟨hx,ht.le⟩
  have h1 := (E.inside_coords ht').1
  have h2 : ‖(E.ε:ℂ)*normal (E.inside x)‖ ≤ tubeRadius := by
    rw [(E.inside_coords ht').2.2,mul_div_cancel₀ _ E.ε_ne]
    exact ht'.2
  have hk := act_mem_knot (dir_norm h1) knotBase_mem
  refine ⟨E.inside,E.unroll,E.inside_smooth ht',?_,?_⟩
  · rw [he]
    exact (tube_smooth.2 _ hk _ h2).comp (E.inside x)
      ((contDiff_act.contDiffAt.comp _ (((dir_smooth h1).comp _ contDiffAt_fst).prodMk
      contDiffAt_const)).prodMk (contDiffAt_const.mul (normal_smooth h1)))
  · filter_upwards [self_mem_nhdsWithin,(continuous_poly.norm.continuousAt.eventually
      (gt_mem_nhds ht)).filter_mono nhdsWithin_le_nhds] with y hy hy'
    have hh : y ∈ tube (E.A.threshold (2*E.η)) := ⟨hy,le_of_lt hy'⟩
    rw [E.at_tube J hh,E.unroll_inside ⟨hy,hh.2.trans E.collar_size.le⟩]
    exact ⟨rfl,rfl⟩

theorem poly_at_R (θ t : ℝ) : ‖poly (E.source E.R θ t)‖ = E.ε := by
  have hr : E.R ∈ Icc 0 E.R := ⟨E.R_pos.le,le_rfl⟩
  have hz := E.profile.polarMap_mem E.cut.pos E.small hr θ
  have he : ‖polarMap E.r (E.R,θ)‖ = E.η * E.A.inner :=
    (E.profile.norm_polarMap E.R_lt θ).trans (E.profile.radius_inner E.small θ)
  have hl := he.trans_le (mul_le_mul_of_nonneg_right
    (show E.η ≤ 2*E.η by linarith [E.cut.pos]) E.A.inner_pos.le)
  rw [E.source_height hr, (E.cut.collar _ ((E.A.mem_cell _).mpr hz.2)
    (E.cut.ne_zero hz) hl).1,he,ε,Equianharmonic.FlatChart.threshold,Equianharmonic.FlatChart.width,
    mul_assoc]

theorem collapse_zero (θ t : ℝ) : E.collapse J (E.source 0 θ t) = (0,cis t) := by
  rw [E.collapse_source J ⟨le_rfl,E.R_pos.le⟩]
  simp only [turned,E.radial.zero,Complex.ofReal_zero,zero_mul,E.target_zero]

theorem regular {x : Pair} (hx : x ∈ threeSphere) (hn : (E.collapse J x).1 ≠ 0) :
    RegularAt (E.collapse J) x := by
  rcases lt_or_ge ‖poly x‖ (E.A.threshold (2*E.η)) with h|h
  · exact E.regular_tube J hx h
  have hle := E.ε_lt.trans_le h
  have he : x ∈ region (Ici E.ε) := ⟨hx,norm_pos_iff.mp (E.pos.trans hle),hle.le⟩
  obtain ⟨ρ,hρ,θ,_,t,_,heq⟩ := E.exists_source ⟨x,he⟩
  change E.source ρ θ t = x at heq
  rw [← heq] at hle hn ⊢
  have h₁ : 0 < ρ := hρ.1.lt_of_ne (by
    rintro rfl
    rw [E.collapse_zero J] at hn
    exact hn rfl)
  have h₂ : ρ < E.R := hρ.2.lt_of_ne fun e =>
    hle.ne (by rw [e,E.poly_at_R])
  exact E.regular_raw J (p := ((ρ,θ),t)) ⟨h₁,h₂⟩

theorem preimage_zero {x : Pair} (hx : x ∈ threeSphere) (hn : (E.collapse J x).1 = 0) :
    ∃ θ ∈ Icc 0 (2*Real.pi), ∃ t ∈ Icc 0 (2*Real.pi), E.source 0 θ t = x := by
  have he : x ∈ region (Ici E.ε) := by
    by_contra h
    have hl : ‖poly x‖ < E.ε := lt_of_not_ge fun h' =>
      h ⟨hx,norm_pos_iff.mp (E.pos.trans_le h'),h'⟩
    rw [E.at_tube J ⟨hx,hl.le.trans E.ε_lt.le⟩] at hn
    exact (E.inside_coords ⟨hx,hl.le.trans E.tube_size.le⟩).1 hn
  obtain ⟨ρ,hρ,θ,hθ,t,ht,heq⟩ := E.exists_source ⟨x,he⟩
  have hz : E.disk ⟨x,he⟩ = 0 := by
    rw [collapse,dite_eq_left he] at hn
    exact (E.pack_zero J).mp hn
  have hu : (⟨_,E.source_mem hρ θ t⟩ : region (Ici E.ε)) = ⟨x,he⟩ := Subtype.ext heq
  have h₀ := E.source_disk hρ θ t
  rw [hu,hz,norm_zero] at h₀
  have hzero := (E.radial.eq_zero_iff hρ).mp h₀.symm
  exact ⟨θ,hθ,t,ht,hzero ▸ (show E.source ρ θ t = x from heq)⟩

end Elastic.Exterior
