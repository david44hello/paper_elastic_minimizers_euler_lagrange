-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Budgets
public import Elastic.StressIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

variable {W : Density 3} {U : Set (Space 3)} {h : Space 3 → Space 3} {y : Field 3}
  {p q s : ℝ}

theorem positive_jacobian (hW : W1 W) (hy : admissible U h W y) :
    ∀ᵐ x ∂volume.restrict U, 0 < (y.grad x).det := by
  have hd := det_measurable hy.2.2.1
  let f := fun x => if 0 < hd.mk _ x then (0 : ℝ≥0∞) else ∞
  have hf : Measurable f :=
    Measurable.ite (measurableSet_lt measurable_const hd.measurable_mk) measurable_const measurable_const
  have hfin : (∫⁻ x in U, f x) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hy.2.2.2
    filter_upwards [hd.ae_eq_mk] with x hx
    unfold f
    rw [← hx]
    split
    · exact zero_le
    · rename_i hn
      rw [hW.2.2.2.1 _ (not_lt.mp hn)]
  filter_upwards [ae_lt_top hf hfin.ne, hd.ae_eq_mk] with x hx hx'
  unfold f at hx
  rw [← hx'] at hx
  split at hx
  · assumption
  · exact False.elim (lt_irrefl _ hx)

theorem coercive_bound (hg : W2 W p q s) :
    ∃ c C : ℝ, 0 < c ∧ ∀ A : Mat 3, 0 < A.det →
      c * ‖A‖ ^ p - C ≤ (W A).toReal := by
  obtain ⟨c,C,hc,_,hgr⟩ := hg
  refine ⟨c,C,hc,fun A hd => le_trans ?_ (hgr A hd).1⟩
  gcongr
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem uniform_growth (hg : W2 W p q s) (hW : W1 W) {V E : ℝ≥0∞} (hV : V < ∞) (hE : E < ∞) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ (U : Set (Space 3)) (h : Space 3 → Space 3) (y : Field 3),
      volume U ≤ V → admissible U h W y → energy U W y ≤ E →
      ∀ F : Mat 3 → ℝ, (∀ A, 0 < A.det → F A ≤ ‖A‖ ^ p + ‖cof A‖ ^ q + A.det ^ (-s)) →
      (∫⁻ x in U, ENNReal.ofReal (F (y.grad x))) ≤ B := by
  obtain ⟨c,C,hc,hC,hgr⟩ := hg
  have hc' := (ENNReal.ofReal_pos.mpr hc).ne'
  refine ⟨(ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal C * V + E),
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hc))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV, hE⟩), ?_⟩
  intro U h y hvol hy he F hF
  have hh : (∫⁻ x in U, ENNReal.ofReal C + W (y.grad x)) ≤ ENNReal.ofReal C * V + E := by
    rw [lintegral_add_left measurable_const, setLIntegral_const]
    exact add_le_add (mul_le_mul_right hvol _) he
  have ht := mul_le_mul_right hh (ENNReal.ofReal c)⁻¹
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hc')] at ht
  refine le_trans (lintegral_mono_ae ?_) ht
  filter_upwards [positive_jacobian hW hy] with x hx
  have hx' := (hgr _ hx).1
  have hreal : c * F (y.grad x) ≤ C + (W (y.grad x)).toReal := by
    have hh' := mul_le_mul_of_nonneg_left (hF _ hx) hc.le
    linarith
  have hb := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul hc.le] at hb
  have hb' := hb.trans ENNReal.ofReal_add_le
  rw [ENNReal.ofReal_toReal (hW.2.1 _ hx).ne] at hb'
  have hb'' := mul_le_mul_right hb' (ENNReal.ofReal c)⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc' ENNReal.ofReal_ne_top, one_mul] at hb''
  exact hb''

theorem finite_growth (hg : W2 W p q s) (hW : W1 W) (hU : volume U < ∞)
    (hy : admissible U h W y) {F : Mat 3 → ℝ}
    (hF : ∀ A, 0 < A.det → F A ≤ ‖A‖ ^ p + ‖cof A‖ ^ q + A.det ^ (-s)) :
    (∫⁻ x in U, ENNReal.ofReal (F (y.grad x))) < ∞ := by
  obtain ⟨B,hB,hbound⟩ := uniform_growth hg hW hU hy.2.2.2
  exact (hbound U h y le_rfl hy le_rfl F hF).trans_lt hB

theorem finite_cofactor_power (hg : W2 W p q s) (hW : W1 W) (hU : volume U < ∞)
    (hy : admissible U h W y) (hq : 1 < q) :
    (∫⁻ x in U, ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) < ∞ := by
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ q)]
  refine finite_growth hg hW hU hy (F := fun A => ‖cof A‖ ^ q) ?_
  intro A hd
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem finite_inverse_power (hg : W2 W p q s) (hW : W1 W) (hU : volume U < ∞)
    (hy : admissible U h W y) :
    (∫⁻ x in U, volumeJac y x ^ (-s)) < ∞ := by
  have ht := finite_growth hg hW hU hy (F := fun A => A.det ^ (-s))
    (fun _ _ => le_add_of_nonneg_left (by positivity))
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) ht
  filter_upwards [positive_jacobian hW hy] with x hx
  exact (ENNReal.ofReal_rpow_of_pos hx).le

theorem finite_cofactor (hg : W2 W p q s) (hW : W1 W) (hU : volume U < ∞)
    (hy : admissible U h W y) (hq : 1 < q) :
    (∫⁻ x in U, ENNReal.ofReal ‖cof (y.grad x)‖) < ∞ := by
  have hfin : (∫⁻ x in U, 1 + ENNReal.ofReal ‖cof (y.grad x)‖ ^ q) < ∞ := by
    rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
    exact ENNReal.add_lt_top.mpr ⟨hU, finite_cofactor_power hg hW hU hy hq⟩
  refine lt_of_le_of_lt (lintegral_mono ?_) hfin
  intro x
  rcases le_total (ENNReal.ofReal ‖cof (y.grad x)‖) 1 with hx | hx
  · exact hx.trans le_self_add
  · exact (ENNReal.le_rpow_self_of_one_le hx hq.le).trans le_add_self

theorem one_plus_energy (hU : volume U < ∞) (hy : admissible U h W y) :
    (∫⁻ x in U, 1 + W (y.grad x)) < ∞ := by
  rw [lintegral_add_left measurable_const, setLIntegral_const, one_mul]
  exact ENNReal.add_lt_top.mpr ⟨hU,hy.2.2.2⟩

theorem stress_not_locally_integrable (hW : W1 W) (hder : W3 W s) (hU : volume U < ∞)
    (hy : admissible U h W y) {K : Set (Space 3)} (hK : K ⊆ U) (hc : IsCompact K)
    (hdiv : (∫⁻ x in K, singularWeight s y x) = ∞) :
    ¬ locallyL1 U (fun x => stress W (y.grad x)) := by
  intro hloc
  obtain ⟨c,C,hc',hC,hw⟩ := hder
  let S : Space 3 → ℝ := fun x => ∑ i, ∑ j, ‖stress W (y.grad x) i j‖
  have hi : Integrable S (volume.restrict K) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      ((hloc i j).integrableOn_compact_subset hK hc).norm))
  have hfin : (∫⁻ x in K, ENNReal.ofReal (S x) +
      ENNReal.ofReal C * (1 + W (y.grad x))) < ∞ := by
    rw [lintegral_add_left' hi.aemeasurable.ennreal_ofReal,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.add_lt_top.mpr
      ⟨(lintegral_ofReal_le_lintegral_eNorm S).trans_lt hi.hasFiniteIntegral,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((lintegral_mono_set hK).trans_lt
         (one_plus_energy hU hy))⟩
  have hh : (∫⁻ x in K, ENNReal.ofReal c * singularWeight s y x) < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (positive_jacobian hW hy)] with x hx
    have hreal : c * ((y.grad x).det ^ (-(s+1)) * ‖cof (y.grad x)‖) ≤
        S x + C * (1 + (W (y.grad x)).toReal) := by
      have hsx : ‖stress W (y.grad x)‖ ≤ S x := frob_le_sum _
      rw [← mul_assoc, show -(s+1) = -s-1 by ring]
      linarith [hw _ hx]
    unfold singularWeight volumeJac
    rw [ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc'.le]
    refine (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_add_le.trans
      (add_le_add le_rfl ?_))
    rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (hW.2.1 _ hx).ne]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hdiv,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc').ne'] at hh
  exact lt_irrefl _ hh

end Elastic
