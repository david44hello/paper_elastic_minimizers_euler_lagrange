-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PlaneDatum
public import Elastic.StressIntegral

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {U : Set (Space n)} {y : Field n} {L : ℝ≥0}

/-- Uniqueness of weak derivatives identifies each entry with a bounded
directional derivative of a scalar Lipschitz extension. -/
theorem weak_entry_bound (hU : IsOpen U) (hy : sobolev U 1 y)
    (hl : LipschitzOnWith L y.val U) (i j : Fin n) :
    ∀ᵐ x ∂volume.restrict U, ‖y.grad x i j‖ ≤ L := by
  have hli : LipschitzOnWith L (fun x => y.val x i) U := by
    intro x hx z hz
    exact (PiLp.edist_apply_le _ _ _).trans (hl hx hz)
  obtain ⟨f, hf, he⟩ := hli.extend_real
  let v := basisVec j
  let d := fun x => lineDeriv ℝ f x v
  let a := fun x => y.grad x i j
  have ha : IntegrableOn a U :=
    (entryCLM i j).integrable_comp
      (memLp_one_iff_integrable.mp (ENNReal.ofReal_one ▸ hy.2.1))
  have hd : LocallyIntegrable d := hf.locallyIntegrable_lineDeriv v
  have hzero : ∀ᵐ x, x ∈ U → a x - d x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (ha.locallyIntegrableOn.sub (hd.locallyIntegrableOn U)) ?_
    intro g hdiff hcomp hs
    obtain ⟨D,hg⟩ := hdiff.lipschitzWith_of_hasCompactSupport hcomp (by simp)
    have hmul : Integrable (fun x => d x * g x) volume := by
      simp_rw [mul_comm (d _)]
      exact (hdiff.continuous.integrable_of_hasCompactSupport hcomp).mul_of_top_left
        (hf.memLp_lineDeriv v)
    have hmul' : Integrable (fun x => a x * g x) volume := by
      have hi : IntegrableOn (fun x => a x * g x) U :=
        ha.mul_of_top_left (hdiff.continuous.memLp_top_of_hasCompactSupport hcomp _)
      exact hi.integrable_of_forall_notMem_eq_zero (by
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun h => hx (hs h)), mul_zero])
    have heq : (∫ x, d x * g x) = ∫ x, a x * g x := by
      have hip := hf.integral_lineDeriv_mul_eq (μ := volume) hg hcomp v
      simp_rw [(hdiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
        map_neg, neg_mul, integral_neg] at hip
      refine hip.trans ?_
      have hleft : (∫ x in U, y.val x i * fderiv ℝ g x v) = ∫ x, fderiv ℝ g x v * f x := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
          (f := fun x => fderiv ℝ g x v * f x) (by
            intro x hx
            have hne : x ∉ tsupport (fun u => fderiv ℝ g u v) :=
              fun h => hx (hs (tsupport_fderiv_apply_subset ℝ v h))
            have h0 := image_eq_zero_of_notMem_tsupport hne
            rw [h0, zero_mul])]
        exact setIntegral_congr_fun hU.measurableSet (fun x hx => by
          rw [show y.val x i = f x from he hx, mul_comm])
      have hright : (∫ x in U, a x * g x) = ∫ x, a x * g x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
        rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from fun h => hx (hs h)), mul_zero]
      rw [← hleft, ← hright]
      exact neg_eq_iff_eq_neg.mpr (hy.2.2 g ⟨hdiff,hcomp,hs⟩ i j)
    change (∫ x, g x * (a x - d x)) = 0
    simp_rw [mul_comm (g _), sub_mul]
    rw [integral_sub hmul' hmul, heq, sub_self]
  filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hU.measurableSet] with x hx hx'
  change ‖a x‖ ≤ L
  rw [sub_eq_zero.mp (hx hx')]
  have hv : ‖v‖ = 1 := by simp [v, basisVec]
  simpa only [hv, mul_one] using (norm_lineDeriv_le_of_lipschitz ℝ hf (x₀ := x) (v := v))

theorem weak_norm_bound (hU : IsOpen U) (hy : sobolev U 1 y)
    (hl : LipschitzOnWith L y.val U) :
    ∀ᵐ x ∂volume.restrict U, ‖y.grad x‖ ≤ (n:ℝ) * (n * L) := by
  have hall : ∀ᵐ x ∂volume.restrict U, ∀ i j, ‖y.grad x i j‖ ≤ L :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => weak_entry_bound hU hy hl i j))
  filter_upwards [hall] with x hx
  refine (frob_le_sum _).trans ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hx i j)

theorem image_norm_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Continuous f) (R : ℝ) :
    ∃ M : ℝ, ∀ A, ‖A‖ ≤ R → ‖f A‖ ≤ M := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨M, fun A hA => hM A (mem_closedBall_zero_iff.mpr hA)⟩

theorem weak_cofactor_bound (hU : IsOpen U) (hy : sobolev U 1 y)
    (hl : LipschitzOnWith L y.val U) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ᵐ x ∂volume.restrict U, ENNReal.ofReal ‖cof (y.grad x)‖ ≤ M := by
  have hc : Continuous (cof (n := n)) := continuous_id.matrix_adjugate.matrix_transpose
  obtain ⟨M,hM⟩ := image_norm_bound hc ((n:ℝ) * (n * L))
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [weak_norm_bound hU hy hl] with x hx
  exact ENNReal.ofReal_le_ofReal (hM _ hx)

end Elastic
