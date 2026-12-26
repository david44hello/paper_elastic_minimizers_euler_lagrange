-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Exterior
public import Elastic.SmoothStraighten

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Equianharmonic

theorem eventually_smooth {c d : ℂ} (h : Normalization c d) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (straight c d) z := by
  have ha : AnalyticAt ℂ (regular c d) 0 := by
    unfold regular
    apply AnalyticAt.prod <;> fun_prop
  filter_upwards [ha.eventually_analyticAt,regular_good h] with z hz hz'
  have hr : ContDiffAt ℝ ∞ (regular c d) z := hz.contDiffAt.restrict_scalars ℝ
  have hs := (Trefoil.contDiffAt_scale (show regular c d z ≠ 0 from
    fun e => hz'.1 (congrArg Prod.fst e))).comp z hr
  have hp := (Trefoil.contDiffAt_phase hz'.1 hz'.2).comp z hr
  have hn : (Trefoil.phase ∘ regular c d) z ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [Function.comp_apply,Trefoil.norm_phase hz'.1 hz'.2]; exact one_ne_zero)
  unfold straight factor
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (((Complex.ofRealCLM.contDiff.contDiffAt.comp z hs).mul contDiffAt_const).mul
    (contDiffAt_const.mul (hp.inv hn)))

theorem flatChart_exists : Nonempty FlatChart := by
  obtain ⟨c,d,h⟩ := normalization_exists
  obtain ⟨v,hv⟩ := shortest_exists
  obtain ⟨H,G,hH,hG,h₀,h₁,h₂,h₃,h₄⟩ := smooth_straighten
    (straight_zero c d) (eventually_smooth h) (straight_deriv h) (w := root)
    norm_hexRoot (Eventually.of_forall (straight_rotation c d)) (half_pos (norm_pos_iff.mpr hv.2.1))
  exact ⟨⟨c,d,v,h,hv,H,G,h₀,h₁,hH,hG,h₂,h₃,h₄⟩⟩

/-- For every admissible singular power, the exterior map exists with the
explicit charts and estimates used in the construction. -/
theorem exterior_exists {b : ℝ} (hb : 0 < b) (hb' : b < 1) : Nonempty (Exterior b) := by
  obtain ⟨A⟩ := flatChart_exists
  exact Exterior.of_chart A hb hb'

end Elastic.Equianharmonic
