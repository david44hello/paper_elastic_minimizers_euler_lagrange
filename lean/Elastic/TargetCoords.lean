-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Pack
public import Elastic.Coordinates

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic

open Complex (I)
open SphereCoords

def cis (t : ℝ) := Complex.exp (t * I)
theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem cis_smooth : ContDiff ℝ ∞ cis :=
  (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

theorem cis_inverse (t : ℝ) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g (cis t) ∧ ∀ᶠ s in 𝓝 t, g (cis s) = s := by
  obtain ⟨g,hg,he⟩ := smooth_scalar_inverse (x := (t:ℂ)*I)
    Complex.contDiff_exp.contDiffAt (Complex.hasDerivAt_exp _) (Complex.exp_ne_zero _)
  refine ⟨Complex.imCLM ∘ g,Complex.imCLM.contDiff.contDiffAt.comp _
    (hg.restrict_scalars ℝ),?_⟩
  have hc : Continuous fun s : ℝ => (s:ℂ)*I := by fun_prop
  filter_upwards [(hc.tendsto t).eventually he] with s hs
  change (g (Complex.exp (s*I))).im = s
  rw [hs,Complex.mul_I_im,Complex.ofReal_re]

namespace Exterior

variable {b : ℝ} (E : Exterior b) (J : Interpolation)

def rim (q : ℂ × ℝ) := E.pack J q.1 (cis q.2)

theorem rim_snd {q : ℂ × ℝ} (hq : ‖q.1‖ ≤ E.R) : (E.rim J q).2 ≠ 0 :=
  unit_snd_ne (E.pack_ne J hq (norm_cis _))

theorem rim_mem {q : ℂ × ℝ} (hq : ‖q.1‖ ≤ E.R) : E.rim J q ∈ Trefoil.threeSphere :=
  E.pack_mem J hq (norm_cis _)

theorem rim_smooth {q : ℂ × ℝ} (hq : ‖q.1‖ ≤ E.R) : ContDiffAt ℝ ∞ (E.rim J) q := by
  have hl : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => J.L ‖p.1‖) q := by
    by_cases he : q.1 = 0
    · have hh := continuous_fst.norm.tendsto q
      rw [he,norm_zero] at hh
      exact contDiffAt_const.congr_of_eventuallyEq (hh.eventually J.start)
    exact J.smooth.contDiffAt.comp q (contDiffAt_fst.norm ℝ he)
  have hw : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ((E.W/E.ε*J.L ‖p.1‖:ℝ):ℂ)*cis p.2) q :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.mul hl)).mul
      (cis_smooth.contDiffAt.comp _ contDiffAt_snd)
  have hn : (q.1,((E.W/E.ε*J.L ‖q.1‖:ℝ):ℂ)*cis q.2) ≠ (0:Pair) :=
    fun e => E.pack_ne J hq (norm_cis _) (congrArg Prod.snd e)
  exact ContDiffAt.comp q (unit_smooth hn) (contDiffAt_fst.prodMk hw)

theorem modulus_inverse {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (E.modulus J u) ∧
      ∀ᶠ v in 𝓝 u, g (E.modulus J v) = v := by
  have hc : ContDiffAt ℝ ∞ (fun x => J.L x / x) u :=
    J.smooth.contDiffAt.div contDiffAt_id hu.1.ne'
  have hd := (hc.differentiableAt (by simp)).hasDerivAt.const_mul (E.W/E.ε)
  exact smooth_scalar_inverse (contDiffAt_const.mul hc) hd
    (mul_ne_zero (div_pos E.W_pos E.pos).ne' (J.slope _ hu).ne)

theorem recover_disk {q : ℂ × ℝ} (hq : ‖q.1‖ < E.R) :
    ∃ g : Pair → ℂ, ContDiffAt ℝ ∞ g (E.rim J q) ∧ ∀ᶠ y in 𝓝 q, g (E.rim J y) = y.1 := by
  have hs := E.rim_snd J hq.le
  have hb : ∀ᶠ y in 𝓝 q, ‖y.1‖ < E.R := continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hq)
  by_cases h0 : q.1 = 0
  · let g : Pair → ℂ := fun y => (E.W/E.ε:ℝ) * normal (y.2,y.1)
    refine ⟨g,contDiffAt_const.mul ((normal_smooth (x := ((E.rim J q).2,(E.rim J q).1)) hs).comp
      (E.rim J q) (f := fun y : Pair => (y.2,y.1)) (contDiffAt_snd.prodMk contDiffAt_fst)),?_⟩
    have he := continuous_fst.norm.tendsto q
    rw [h0,norm_zero] at he
    filter_upwards [hb, he.eventually J.start] with y hy hl
    let a : ℝ := E.W/E.ε
    have ha : 0 < a := div_pos E.W_pos E.pos
    have hn : ((a:ℂ)*cis y.2,y.1) ≠ (0:Pair) := fun e =>
      mul_ne_zero (show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne') (Complex.exp_ne_zero _)
        (congrArg Prod.fst e)
    change (a:ℂ)*normal ((E.rim J y).2,(E.rim J y).1) = y.1
    unfold rim pack
    rw [hl,mul_one]
    have eq : ∀ v w : ℂ, ((SphereCoords.unit (v,w)).2,(SphereCoords.unit (v,w)).1) =
        SphereCoords.unit (w,v) := by
      intro v w
      simp only [SphereCoords.unit,length,add_comm]
    rw [eq,normal_unit hn]
    simp only [normal,norm_mul,norm_cis,Complex.norm_real,Real.norm_of_nonneg ha.le,mul_one]
    exact mul_div_cancel₀ _ (by exact_mod_cast ha.ne')
  have hp : (E.rim J q).1 ≠ 0 := (E.pack_zero J).not.mpr h0
  have hf : ContDiffAt ℝ ∞ ratio (E.rim J q) :=
    (contDiffAt_snd.norm ℝ hs).div (contDiffAt_fst.norm ℝ hp) (norm_ne_zero_iff.mpr hp)
  obtain ⟨g,hg,he⟩ := E.modulus_inverse J (u := ‖q.1‖) ⟨norm_pos_iff.mpr h0,hq.trans E.R_lt⟩
  have heq : ratio (E.rim J q) = E.modulus J ‖q.1‖ := E.pack_ratio J hq.le (norm_cis _)
  rw [← heq] at hg
  refine ⟨fun y => (g (ratio y):ℂ)*dir y.1,
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hg.comp _ hf)).mul
      ((dir_smooth hp).comp _ contDiffAt_fst),?_⟩
  filter_upwards [hb,(continuous_fst.tendsto q).eventually_ne h0,
    (continuous_fst.norm.tendsto q).eventually he] with y hy hn h
  have hd := (E.pack_dir J hy.le (norm_cis y.2)).1
  rw [rim,E.pack_ratio J hy.le (norm_cis _),hd,h,dir_cancel hn]

theorem rim_coordinates {q : ℂ × ℝ} (hq : ‖q.1‖ < E.R) : CoordinatesAt (E.rim J) q := by
  obtain ⟨f,hf,he⟩ := E.recover_disk J hq
  obtain ⟨g,hg,hg'⟩ := cis_inverse q.2
  have hd : dir (E.rim J q).2 = cis q.2 := (E.pack_dir J hq.le (norm_cis _)).2
  rw [← hd] at hg
  refine ⟨E.rim_smooth J hq.le,fun x => (f x,g (dir x.2)),
    hf.prodMk (hg.comp (E.rim J q) (f := dir ∘ Prod.snd)
      ((dir_smooth (E.rim_snd J hq.le)).comp _ contDiffAt_snd)),?_⟩
  filter_upwards [he,(continuous_snd.tendsto q).eventually hg',
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hq)] with y hy hy' hb
  refine Prod.ext hy ?_
  change g (dir (E.pack J y.1 (cis y.2)).2) = y.2
  rwa [(E.pack_dir J (le_of_lt hb) (norm_cis _)).2]

end Exterior
end Elastic
