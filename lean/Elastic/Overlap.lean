-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.MakeExterior

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Exterior
open InsideOut Equianharmonic Trefoil
open Complex (I)
variable {b : ℝ} (E : Exterior b)

def P := basePhase E.A.c E.A.d
def W := E.A.width ^ 6

theorem norm_P : ‖E.P‖ = 1 := basePhase_norm E.A.norm
theorem W_pos : 0 < E.W := pow_pos E.A.width_pos _

def disk (x : region (Ici E.ε)) : ℂ := E.P * (E.Y x).1
def circle (x : region (Ici E.ε)) : ℂ := (E.Y x).2

theorem norm_disk (x : region (Ici E.ε)) : ‖E.disk x‖ = ‖((E.Y x).1 : ℂ)‖ := by
  rw [disk,norm_mul,E.norm_P,one_mul]

theorem disk_le (x : region (Ici E.ε)) : ‖E.disk x‖ ≤ E.R := by
  rw [E.norm_disk]
  exact mem_closedBall_zero_iff.mp (E.Y x).1.2

theorem norm_circle (x : region (Ici E.ε)) : ‖E.circle x‖ = 1 := Circle.norm_coe _

theorem poly_circle (x : region (Ici E.ε)) :
    (‖poly x‖ : ℂ) * E.circle x = poly x := by
  have he : (E.Y x).2 = angle (Ici E.ε) x := E.isFibreMap.descent_snd _
  rw [circle,he]
  exact mul_div_cancel₀ _ (show (‖poly x‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr x.2.2.1)

theorem source_height {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) (θ t : ℝ) :
    ‖poly (E.source ρ θ t)‖ = E.A.height (polarMap E.r (ρ,θ)) := by
  have hz := E.profile.polarMap_mem E.cut.pos E.small hρ θ
  have hc := (E.A.mem_cell _).mpr hz.2
  have hn := E.cut.ne_zero hz
  rw [source,norm_poly_flow,E.A.point_eq hc hn,Complex.norm_real,FlatChart.height,
    Real.norm_of_nonneg (pow_pos (E.A.scale_pos hc hn) 6).le]

theorem source_disk {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) (θ t : ℝ) :
    ‖E.disk ⟨_, E.source_mem hρ θ t⟩‖ = E.k ρ := by
  rw [E.norm_disk, (E.Y_source hρ θ t).1, norm_exp_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (E.radial.nonneg hρ)]

theorem collar_radius {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) {θ t : ℝ}
    (hc : ‖poly (E.source ρ θ t)‖ ≤ E.A.threshold (2*E.η)) :
    ‖polarMap E.r (ρ,θ)‖ ≤ 2*E.η*E.A.inner ∧ 1/2 ≤ ρ := by
  have hz := E.profile.polarMap_mem E.cut.pos E.small hρ θ
  have hr : ρ < 1 := hρ.2.trans_lt (sub_lt_self _ E.cut.pos)
  rw [E.source_height hρ] at hc
  have hle : ‖polarMap E.r (ρ,θ)‖ ≤ 2*E.η*E.A.inner :=
    le_of_not_gt fun h => (E.cut.away _ ((E.A.mem_cell _).mpr hz.2) h).not_ge hc
  refine ⟨hle,?_⟩
  rw [E.profile.norm_polarMap hr, radius] at hle
  have h := (mul_le_mul_of_nonneg_left (E.profile.le ρ θ) (sub_nonneg.mpr hr.le)).trans hle
  have hw := (mul_le_mul_iff_left₀ E.A.inner_pos).mp h
  linarith [E.cut.small]

private theorem polar_phase {D : ℝ} (hd : 0 < D) {p c : ℂ} (θ : ℝ)
    (he : ((D:ℂ)*Complex.exp (θ*I)) * p = (D:ℂ)*c) :
    p = c * Complex.exp ((-θ : ℝ)*I) := by
  have hn : (D:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [mul_assoc] at he
  rw [Complex.ofReal_neg,neg_mul,Complex.exp_neg,← mul_left_cancel₀ hn he]
  rw [mul_comm _ p,mul_inv_cancel_right₀ (Complex.exp_ne_zero _)]

theorem collar_formula (x : region (Ici E.ε)) (hc : ‖poly x‖ ≤ E.A.threshold (2*E.η)) :
    1/2 ≤ ‖E.disk x‖ ∧ E.disk x = (‖E.disk x‖ : ℂ) * phase x ∧
    ‖poly x‖ = E.W * (1 - ‖E.disk x‖)^6 := by
  obtain ⟨ρ,hρ,θ,_,t,_,he⟩ := E.exists_source x
  have hh : (⟨_,E.source_mem hρ θ t⟩ : region (Ici E.ε)) = x := Subtype.ext he
  rw [← hh] at hc ⊢
  obtain ⟨h₁,h₂⟩ := E.collar_radius hρ (θ := θ) (t := t) hc
  have hz := E.profile.polarMap_mem E.cut.pos E.small hρ θ
  have hr : ρ < 1 := hρ.2.trans_lt (sub_lt_self _ E.cut.pos)
  obtain ⟨ht,hp⟩ := E.cut.collar _ ((E.A.mem_cell _).mpr hz.2) (E.cut.ne_zero hz) h₁
  rw [E.profile.norm_polarMap hr] at hp ht
  have hphase : phase (E.A.point (polarMap E.r (ρ,θ))) = E.P * Complex.exp ((-θ:ℝ)*I) :=
    polar_phase (E.profile.radius_pos hr θ) θ hp
  rw [E.source_disk hρ,E.near_one ρ h₂]
  refine ⟨h₂,?_,?_⟩
  · rw [disk,(E.Y_source hρ θ t).1,E.near_one ρ h₂]
    change _ = _ * phase (flow t _)
    rw [flow_eq_act,phase_act (Complex.norm_exp_ofReal_mul_I _),hphase]
    ring
  · change ‖poly (E.source ρ θ t)‖ = _
    rw [E.source_height hρ,ht,radius,E.profile.of_half_le _ h₂,W,FlatChart.width]
    ring

end Elastic.Exterior
