-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Uniformize
public import Elastic.TrefoilSmooth

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped PeriodPair Topology ContDiff ComplexConjugate
namespace Elastic.Equianharmonic
open Trefoil (act scale phase dilate)

/-! Multiplying the two elliptic functions by the powers of their pole orders
straightens the puncture. We choose the angular coordinate so that it also
agrees with the knot coordinate of the tubular neighbourhood. -/

def regular (c d z : ℂ) : ℂ × ℂ :=
  (c * (z ^ 3 * periods.derivWeierstrassPExcept 0 z - 2),
    d * (z ^ 2 * periods.weierstrassPExcept 0 z + 1))

variable {c d z : ℂ}

theorem regular_zero (c d : ℂ) : regular c d 0 = (-2 * c, d) := by
  simp [regular]; ring

theorem regular_eq (c d : ℂ) (hz : z ≠ 0) :
    regular c d z = act z (chart c d z) := by
  have hl : (0 : ℂ) ∈ periods.lattice := zero_mem _
  unfold regular act chart
  rw [periods.derivWeierstrassPExcept_def ⟨0,hl⟩, periods.weierstrassPExcept_def ⟨0,hl⟩]
  simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), div_zero]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

theorem regular_rotation (c d z : ℂ) : regular c d (root * z) = regular c d z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [regular_eq c d (mul_ne_zero root_ne_zero hz), regular_eq c d hz, chart_root_mul]
  simp only [act,Trefoil.monodromy,mul_pow,root_cube,← inv_root_sq]
  have hw := root_ne_zero
  apply Prod.ext <;> dsimp <;> field_simp

theorem regular_smooth (c d : ℂ) : ContDiffAt ℝ ∞ (regular c d) 0 := by
  have h : AnalyticAt ℂ (regular c d) 0 := by
    unfold regular
    apply AnalyticAt.prod <;> fun_prop
  exact h.contDiffAt.restrict_scalars ℝ

theorem regular_ne (h : Normalization c d) :
    (regular c d 0).1 ≠ 0 ∧ (regular c d 0).2 ≠ 0 := by
  rw [regular_zero]
  exact ⟨mul_ne_zero (by norm_num) h.left_ne_zero,h.right_ne_zero⟩

theorem regular_zero_ne (h : Normalization c d) : regular c d 0 ≠ 0 :=
  fun e => (regular_ne h).1 (congrArg Prod.fst e)

def baseScale (c d : ℂ) := scale (regular c d 0)
def basePhase (c d : ℂ) := phase (regular c d 0)

theorem baseScale_pos (h : Normalization c d) : 0 < baseScale c d :=
  (Trefoil.scale_spec (regular_zero_ne h)).1

theorem basePhase_norm (h : Normalization c d) : ‖basePhase c d‖ = 1 :=
  Trefoil.norm_phase (regular_ne h).1 (regular_ne h).2

theorem basePhase_ne (h : Normalization c d) : basePhase c d ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [basePhase_norm h]; exact one_ne_zero)

def factor (c d z : ℂ) : ℂ :=
  (scale (regular c d z) : ℂ) / (baseScale c d : ℂ) *
    (basePhase c d / phase (regular c d z))

def straight (c d z : ℂ) : ℂ := z * factor c d z

theorem factor_zero (h : Normalization c d) : factor c d 0 = 1 := by
  have h₁ : (baseScale c d : ℂ) ≠ 0 := by exact_mod_cast (baseScale_pos h).ne'
  change (baseScale c d : ℂ) / (baseScale c d : ℂ) * (basePhase c d / basePhase c d) = 1
  rw [div_self h₁, div_self (basePhase_ne h), mul_one]

theorem factor_smooth (h : Normalization c d) : ContDiffAt ℝ ∞ (factor c d) 0 := by
  have hs := (Trefoil.contDiffAt_scale (regular_zero_ne h)).comp 0 (regular_smooth c d)
  have hp := (Trefoil.contDiffAt_phase (regular_ne h).1 (regular_ne h).2).comp 0
    (regular_smooth c d)
  have hn : (phase ∘ regular c d) 0 ≠ 0 := basePhase_ne h
  unfold factor
  simp only [div_eq_mul_inv]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hs).mul contDiffAt_const).mul
    (contDiffAt_const.mul (hp.inv hn))

theorem straight_zero (c d : ℂ) : straight c d 0 = 0 := zero_mul _

theorem straight_rotation (c d z : ℂ) : straight c d (root * z) = root * straight c d z := by
  unfold straight factor
  rw [regular_rotation, mul_assoc]

theorem straight_smooth (h : Normalization c d) : ContDiffAt ℝ ∞ (straight c d) 0 :=
  contDiffAt_id.mul (factor_smooth h)

theorem straight_deriv (h : Normalization c d) :
    HasFDerivAt (straight c d) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hd := (factor_smooth h).differentiableAt (by simp)
  change HasFDerivAt (id * factor c d) _ _
  simpa [factor_zero h] using!
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul hd.hasFDerivAt

theorem scale_regular (h : Normalization c d) (hz : z ∉ periods.lattice) :
    ‖z‖ * scale (regular c d z) = scale (chart c d z) := by
  have h0 : z ≠ 0 := fun e => hz (by rw [e]; exact zero_mem _)
  have hx := Trefoil.ne_zero_of_poly (show Trefoil.poly (chart c d z) ≠ 0 by
    rw [poly_chart h hz]; exact one_ne_zero)
  have hne : regular c d z ≠ 0 := by
    rw [regular_eq c d h0]
    intro he
    have he' := congrArg Trefoil.poly he
    rw [Trefoil.poly_act, poly_chart h hz, mul_one] at he'
    exact pow_ne_zero 6 h0 (he'.trans (by simp [Trefoil.poly]))
  obtain ⟨hp,he⟩ := Trefoil.scale_spec hne
  refine (Trefoil.scale_eq hx (mul_pos (norm_pos_iff.mpr h0) hp) ?_).symm
  rw [regular_eq c d h0] at he ⊢
  simp only [Trefoil.sqNorm, act, norm_mul, norm_pow] at he ⊢
  rw [← he]
  ring

theorem phase_dilate {l : ℝ} (hl : 0 < l) (x : ℂ × ℂ) :
    phase (dilate l x) = phase x := by
  have h : (dilate l x).1 * conj (dilate l x).2 =
      (l : ℂ) ^ 5 * (x.1 * conj x.2) := by
    simp only [dilate,map_mul,map_pow,Complex.conj_ofReal]
    ring
  unfold phase
  rw [h,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hl.le]
  push_cast
  exact mul_div_mul_left _ _ (pow_ne_zero _ (by exact_mod_cast hl.ne'))

theorem phase_regular (c d : ℂ) (hz : z ≠ 0) :
    phase (regular c d z) = z / (‖z‖ : ℂ) * phase (chart c d z) := by
  have hp := norm_pos_iff.mpr hz
  have h1 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,norm_norm,div_self hp.ne']
  have eq := congrArg (fun t => act t (chart c d z))
    (div_mul_cancel₀ z (show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast hp.ne'))
  rw [regular_eq c d hz, ← eq]
  rw [Trefoil.act_mul, Trefoil.phase_act h1]
  exact congrArg _ (phase_dilate hp (chart c d z))

theorem regular_good (h : Normalization c d) :
    ∀ᶠ z in 𝓝 (0:ℂ), (regular c d z).1 ≠ 0 ∧ (regular c d z).2 ≠ 0 := by
  have hc := (regular_smooth c d).continuousAt
  exact (hc.fst.eventually_ne (regular_ne h).1).and (hc.snd.eventually_ne (regular_ne h).2)

theorem norm_straight (h : Normalization c d) (hz : z ∉ periods.lattice)
    (hu : (regular c d z).1 ≠ 0) (hv : (regular c d z).2 ≠ 0) :
    ‖straight c d z‖ * baseScale c d = scale (chart c d z) := by
  have hr : regular c d z ≠ 0 := fun e => hu (congrArg Prod.fst e)
  have hp := (Trefoil.scale_spec hr).1
  have hb := baseScale_pos h
  rw [← scale_regular h hz]
  simp only [straight,factor,norm_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,
    Real.norm_of_nonneg hb.le,basePhase_norm h,Trefoil.norm_phase hu hv,div_one,mul_one]
  field_simp

theorem phase_straight (h : Normalization c d) (hz : z ∉ periods.lattice)
    (hu : (regular c d z).1 ≠ 0) (hv : (regular c d z).2 ≠ 0) :
    straight c d z * phase (chart c d z) = (‖straight c d z‖ : ℂ) * basePhase c d := by
  have h₀ : z ≠ 0 := fun e => hz (by rw [e]; exact zero_mem _)
  have h₁ : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h₀
  have he := phase_regular c d h₀
  have h₂ : phase (chart c d z) ≠ 0 := by
    intro e
    have hn := Trefoil.norm_phase hu hv
    rw [he,e] at hn
    simp at hn
  have hb : (baseScale c d : ℂ) ≠ 0 := by exact_mod_cast (baseScale_pos h).ne'
  have eq := congrArg Complex.ofReal ((norm_straight h hz hu hv).trans (scale_regular h hz).symm)
  push_cast at eq
  conv_lhs =>
    unfold straight factor
    rw [he]
  field_simp
  linear_combination -basePhase c d * eq

end Elastic.Equianharmonic
