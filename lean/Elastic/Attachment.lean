-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Overlap
public import Elastic.SphereCoords

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic
open SphereCoords Trefoil

/-- Radial interpolation for writing the attached manifold directly as the
standard sphere. The second-to-first modulus ratio decreases with the radius. -/
structure Interpolation where
  L : ℝ → ℝ
  smooth : ContDiff ℝ ∞ L
  start : L =ᶠ[𝓝 0] fun _ => 1
  finish : ∀ u, 1/2 ≤ u → L u = u*(1-u)^6
  pos : ∀ u ∈ Ico (0:ℝ) 1, 0 < L u
  slope : ∀ u ∈ Ioo (0:ℝ) 1, deriv (fun x => L x / x) u < 0
  anti : StrictAntiOn (fun x => L x / x) (Ioo (0:ℝ) 1)

namespace Exterior
variable {b : ℝ} (E : Exterior b) (J : Interpolation)

def pack (z w : ℂ) : Pair := unit (z, ((E.W / E.ε * J.L ‖z‖ : ℝ) : ℂ) * w)

def outside (x : region (Ici E.ε)) := E.pack J (E.disk x) (E.circle x)

def inside (x : Pair) := unit (phase x,poly x / (E.ε:ℂ))

def collapse (x : Pair) := open Classical in
  if h : x ∈ region (Ici E.ε) then E.outside J ⟨x,h⟩ else E.inside x

theorem at_exterior (x : region (Ici E.ε)) : E.collapse J x = E.outside J x := by
  rw [collapse,dite_eq_left x.2]

theorem R_lt : E.R < 1 := sub_lt_self _ E.cut.pos

theorem R_half : 1/2 < E.R := by unfold R; linarith [E.small]

theorem ε_eq : E.ε = E.W * (1 - E.R)^6 := by
  rw [ε,Equianharmonic.FlatChart.threshold,W,R,sub_sub_cancel,mul_pow,mul_comm]

theorem ε_ne : (E.ε:ℂ) ≠ 0 := by exact_mod_cast E.pos.ne'

theorem phase_norm {x : Pair} (hx : x ∈ tube tubeRadius) : ‖phase x‖ = 1 :=
  norm_phase (tube_ne_zero le_rfl hx).1 (tube_ne_zero le_rfl hx).2

theorem phase_ne {x : Pair} (hx : x ∈ tube tubeRadius) : phase x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm hx]; exact one_ne_zero)

theorem agree (x : region (Ici E.ε)) (hx : ‖poly x‖ ≤ E.A.threshold (2*E.η)) :
    E.outside J x = E.inside x := by
  obtain ⟨hr,he,hf⟩ := E.collar_formula x hx
  have hp := phase_ne (x := x) ⟨x.2.1,hx.trans E.collar_size.le⟩
  refine unit_rescale (x := (phase x,poly x / (E.ε:ℂ))) (y :=
    (E.disk x, ((E.W / E.ε * J.L ‖E.disk x‖ : ℝ) : ℂ) * E.circle x))
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hr)
    (fun e => hp (congrArg Prod.fst e)) he ?_
  change ((E.W / E.ε * J.L ‖E.disk x‖ : ℝ) : ℂ) * E.circle x =
    (‖E.disk x‖:ℂ) * (poly x / E.ε)
  have eq := E.poly_circle x
  rw [hf] at eq
  rw [J.finish _ hr,← eq]
  push_cast
  ring

theorem at_tube {x : Pair} (hx : x ∈ tube (E.A.threshold (2*E.η))) :
    E.collapse J x = E.inside x := by
  unfold collapse
  split
  · exact E.agree J _ hx.2
  · rfl

theorem inside_nonzero {x : Pair} (hx : x ∈ tube tubeRadius) :
    (phase x,poly x / (E.ε:ℂ)) ≠ (0:Pair) := fun h => phase_ne hx (congrArg Prod.fst h)

theorem inside_mem {x : Pair} (hx : x ∈ tube tubeRadius) : E.inside x ∈ threeSphere :=
  unit_mem (E.inside_nonzero hx)

theorem inside_smooth {x : Pair} (hx : x ∈ tube tubeRadius) : ContDiffAt ℝ ∞ E.inside x := by
  have hp := contDiffAt_phase (tube_ne_zero le_rfl hx).1 (tube_ne_zero le_rfl hx).2
  exact (unit_smooth (E.inside_nonzero hx)).comp x
    (hp.prodMk (contDiff_poly.contDiffAt.div_const _))

theorem inside_coords {x : Pair} (hx : x ∈ tube tubeRadius) :
    (E.inside x).1 ≠ 0 ∧ dir (E.inside x).1 = phase x ∧
    normal (E.inside x) = poly x / (E.ε:ℂ) := by
  have hp := E.inside_nonzero hx
  refine ⟨unit_fst_ne (phase_ne hx),(dir_unit_fst hp).trans (dir_of_unit (phase_norm hx)),?_⟩
  rw [inside,normal_unit hp]
  simp [normal,phase_norm hx]

theorem inside_ratio {x : Pair} (hx : x ∈ tube tubeRadius) :
    ratio (E.inside x) = ‖poly x‖/E.ε := by
  rw [← norm_normal,(E.inside_coords hx).2.2,norm_div,Complex.norm_real,
    Real.norm_of_nonneg E.pos.le]

theorem weight_pos {u : ℝ} (hu : 0 ≤ u) (hr : u ≤ E.R) : 0 < E.W / E.ε * J.L u :=
  mul_pos (div_pos E.W_pos E.pos) (J.pos u ⟨hu,hr.trans_lt E.R_lt⟩)

theorem pack_ne {z w : ℂ} (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) :
    ((E.W / E.ε * J.L ‖z‖ : ℝ) : ℂ) * w ≠ 0 := by
  have hp := E.weight_pos J (norm_nonneg z) hz
  exact mul_ne_zero (by exact_mod_cast hp.ne') (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))

theorem pack_mem {z w : ℂ} (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) :
    E.pack J z w ∈ threeSphere :=
  unit_mem (fun h => E.pack_ne J hz hw (congrArg Prod.snd h))

theorem collapse_mem {x : Pair} (hx : x ∈ threeSphere) : E.collapse J x ∈ threeSphere := by
  by_cases h : E.ε ≤ ‖poly x‖
  · have he : x ∈ region (Ici E.ε) := ⟨hx,norm_pos_iff.mp (E.pos.trans_le h),h⟩
    rw [collapse,dite_eq_left he]
    exact E.pack_mem J (E.disk_le _) (E.norm_circle _)
  · have ht : x ∈ tube (E.A.threshold (2*E.η)) :=
      ⟨hx,((not_le.mp h).trans E.ε_lt).le⟩
    rw [E.at_tube J ht]
    exact E.inside_mem ⟨hx,ht.2.trans E.collar_size.le⟩

theorem outside_cont : Continuous (E.outside J) := by
  have hd : Continuous E.disk := continuous_const.mul
    (continuous_subtypeVal.comp E.Y.continuous.fst)
  have hw : Continuous E.circle := continuous_subtypeVal.comp E.Y.continuous.snd
  have hl := Complex.continuous_ofReal.comp
    ((continuous_const (y := E.W/E.ε)).mul (J.smooth.continuous.comp hd.norm))
  have hp := hd.prodMk (hl.mul hw)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (unit_smooth (x := (E.disk x,((E.W/E.ε*J.L ‖E.disk x‖:ℝ):ℂ)*E.circle x))
    (fun h => E.pack_ne J (E.disk_le x) (E.norm_circle x) (congrArg Prod.snd h))).continuousAt.comp
      (f := fun x => (E.disk x,((E.W/E.ε*J.L ‖E.disk x‖:ℝ):ℂ)*E.circle x)) hp.continuousAt

theorem collapse_cont : ContinuousOn (E.collapse J) threeSphere := by
  intro x hx
  rcases lt_or_ge ‖poly x‖ (E.A.threshold (2*E.η)) with h|h
  · have hg : E.collapse J =ᶠ[𝓝[threeSphere] x] E.inside := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_poly.norm.continuousAt.eventually (gt_mem_nhds h)).filter_mono
          nhdsWithin_le_nhds] with y hy hy'
      exact E.at_tube J ⟨hy,le_of_lt hy'⟩
    exact (E.inside_smooth ⟨hx,h.le.trans E.collar_size.le⟩).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      hg (E.at_tube J ⟨hx,h.le⟩)
  · have he := E.ε_lt.trans_le h
    have hc : ContinuousOn (E.collapse J) (region (Ici E.ε)) :=
      continuousOn_iff_continuous_domRestrict.mpr
        ((E.outside_cont J).congr fun y => (E.at_exterior J y).symm)
    have hn : region (Ici E.ε) ∈ 𝓝[threeSphere] x := by
      filter_upwards [self_mem_nhdsWithin,
        (continuous_poly.norm.continuousAt.eventually (lt_mem_nhds he)).filter_mono
          nhdsWithin_le_nhds] with y hy hy'
      exact ⟨hy,norm_pos_iff.mp (E.pos.trans hy'),le_of_lt hy'⟩
    exact (hc x ⟨hx,norm_pos_iff.mp (E.pos.trans he),he.le⟩).mono_of_mem_nhdsWithin hn

def unroll (y : Pair) := tubePoint (act (dir y.1) knotBase) ((E.ε:ℂ)*normal y)

theorem unroll_inside {x : Pair} (hx : x ∈ tube tubeRadius) :
    E.unroll (E.inside x) = x := by
  obtain ⟨-,he,hf⟩ := E.inside_coords hx
  rw [unroll,he,hf,mul_div_cancel₀ _ E.ε_ne,tubePoint_act_phase le_rfl hx]

theorem unroll_data {y : Pair} (hy : y.1 ≠ 0) (hr : ratio y ≤ 1) :
    act (dir y.1) knotBase ∈ knot ∧ ‖(E.ε:ℂ)*normal y‖ ≤ E.ε := by
  constructor
  · exact act_mem_knot (dir_norm hy) knotBase_mem
  · rw [norm_mul,norm_normal,Complex.norm_real,Real.norm_of_nonneg E.pos.le]
    exact mul_le_of_le_one_right E.pos.le hr

theorem unroll_spec {y : Pair} (hy : y.1 ≠ 0) (hr : ratio y ≤ 1) :
    E.unroll y ∈ tube E.ε ∧ phase (E.unroll y) = dir y.1 ∧
      poly (E.unroll y) = (E.ε:ℂ)*normal y := by
  obtain ⟨hk,hw⟩ := E.unroll_data hy hr
  have hw' := hw.trans E.tube_size.le
  have hp := poly_tubePoint hk hw'
  refine ⟨⟨tubePoint_mem hk hw',hp.symm ▸ hw⟩,?_,hp⟩
  rw [unroll,phase_tubePoint hk hw',phase_act (dir_norm hy),phase_knotBase,mul_one]

theorem collapse_unroll {y : Pair} (hm : y ∈ threeSphere) (hy : y.1 ≠ 0) (hr : ratio y ≤ 1) :
    E.collapse J (E.unroll y) = y := by
  obtain ⟨hx,hp,hq⟩ := E.unroll_spec hy hr
  rw [E.at_tube J ⟨hx.1,hx.2.trans E.ε_lt.le⟩,inside,hp,hq,
    mul_div_cancel_left₀ _ E.ε_ne,normal_form hm hy]

theorem unroll_smooth {y : Pair} (hy : y.1 ≠ 0) (hr : ratio y ≤ 1) :
    ContDiffAt ℝ ∞ E.unroll y := by
  obtain ⟨hk,hw⟩ := E.unroll_data hy hr
  exact (tube_smooth.2 _ hk _ (hw.trans E.tube_size.le)).comp y
    ((contDiff_act.contDiffAt.comp y (((dir_smooth hy).comp y contDiffAt_fst).prodMk
      contDiffAt_const)).prodMk (contDiffAt_const.mul (normal_smooth hy)))

end Exterior
end Elastic
