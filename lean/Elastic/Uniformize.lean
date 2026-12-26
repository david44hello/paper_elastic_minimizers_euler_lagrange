-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Equianharmonic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped PeriodPair Topology ContDiff
namespace Elastic.Equianharmonic

theorem normalization_exists : ∃ c d : ℂ, Normalization c d := by
  apply exists_normalization
  apply g₃_ne_zero
  rw [← periods.weierstrassCurve_Δ]
  exact periods.weierstrassCurve_Δ_ne_zero

variable {c d : ℂ}

theorem chart_eq_iff (h : Normalization c d) {z t : ℂ}
    (hz : z ∉ periods.lattice) (ht : t ∉ periods.lattice) :
    chart c d z = chart c d t ↔ proj z = proj t := by
  constructor
  · intro e
    have h₁ : ℘'[periods] z = ℘'[periods] t :=
      mul_left_cancel₀ h.left_ne_zero (congrArg Prod.fst e)
    have h₂ : ℘[periods] z = ℘[periods] t :=
      mul_left_cancel₀ h.right_ne_zero (congrArg Prod.snd e)
    apply periods.weierstrassPointEquiv.injective
    unfold proj
    rw [periods.weierstrassPointEquiv_mk, periods.weierstrassPointEquiv_mk,
      periods.weierstrassPoint_of_notMem hz, periods.weierstrassPoint_of_notMem ht]
    congr 1
    rw [h₁]
  · exact fun e => congrArg (torusChart c d) e

theorem chart_onto (h : Normalization c d) {y : ℂ × ℂ} (hy : Trefoil.poly y = 1) :
    ∃ z ∉ periods.lattice, chart c d z = y := by
  obtain ⟨z,hz,he⟩ := periods.exists_weierstrassP_eq (y.2 / d)
  have hv : d * ℘[periods] z = y.2 := by rw [he, mul_div_cancel₀ _ h.right_ne_zero]
  have hu := poly_chart h hz
  change (c * ℘'[periods] z) ^ 2 + (d * ℘[periods] z) ^ 3 = 1 at hu
  rw [hv] at hu
  have heq : (c * ℘'[periods] z) ^ 2 = y.1 ^ 2 :=
    add_right_cancel (hu.trans hy.symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h₁|h₁
  · exact ⟨z,hz,Prod.ext h₁ hv⟩
  · refine ⟨-z, fun hm => hz (by simpa using periods.lattice.neg_mem hm), ?_⟩
    simp only [chart, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg,
      mul_neg, h₁, neg_neg, hv]

/-- The quotient by the triangular lattice, punctured at the origin, parametrizes
the whole affine fibre without repetitions. -/
theorem toCurve_bijective (h : Normalization c d) : Function.Bijective (toCurve h) := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    obtain ⟨z,rfl⟩ := proj_surjective x
    obtain ⟨t,rfl⟩ := proj_surjective y
    exact Subtype.ext ((chart_eq_iff h (proj_eq_zero.not.mp hx) (proj_eq_zero.not.mp hy)).mp
      (congrArg Subtype.val e))
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,he⟩ := chart_onto h hy.1
    exact ⟨⟨proj z, proj_eq_zero.not.mpr hz⟩,Subtype.ext he⟩

end Elastic.Equianharmonic
