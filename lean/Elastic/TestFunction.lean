-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Elastic

private lemma basisVec_self {n : ℕ} (k : Fin n) : basisVec k k = 1 := by
  unfold basisVec
  rw [PiLp.single_apply, ite_eq_left rfl]

private lemma basisVec_ne {n : ℕ} {k k' : Fin n} (hk : k' ≠ k) : basisVec k k' = 0 := by
  unfold basisVec
  rw [PiLp.single_apply, ite_eq_right hk]

theorem bad_test {n : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {F : Space n → Mat n} (h : ¬ locallyL1 U F) :
    ∃ φ : Space n → Space n, test U φ ∧
      ¬ IntegrableOn (fun x => pairing (F x) (jac φ x)) U := by
  by_contra h_no
  apply h
  intro i j c hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hc
  let rOut : ℝ := ε / 2
  let rIn : ℝ := rOut / 2
  have hrOut_pos : 0 < rOut := half_pos hε
  have hrIn_pos : 0 < rIn := half_pos hrOut_pos
  have hrIn_lt : rIn < rOut := half_lt_self hrOut_pos
  have hrOut_lt : rOut < ε := half_lt_self hε
  let η : ContDiffBump c := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let proj_j : Space n →L[ℝ] ℝ := EuclideanSpace.proj j
  let L : Space n →L[ℝ] Space n := proj_j.smulRight (basisVec i)
  have hL_apply (v : Space n) : L v = v j • basisVec i := by
    simp only [L, proj_j, ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj]
  let φ : Space n → Space n := fun x => η x • L x
  have hsupp : Function.support φ ⊆ Function.support (η : Space n → ℝ) :=
    fun x hx h0 => hx (show η x • L x = 0 by rw [h0, zero_smul])
  have hφ_test : test U φ := by
    refine ⟨ContDiff.fun_smul η.contDiff L.contDiff,
      HasCompactSupport.mono η.hasCompactSupport hsupp, ?_⟩
    refine (tsupport_smul_subset_left (η : Space n → ℝ) (L : Space n → Space n)).trans ?_
    rw [η.tsupport_eq]
    exact (closedBall_subset_ball hrOut_lt).trans hball
  have hInt : IntegrableOn (fun x => pairing (F x) (jac φ x)) U := by
    by_contra hni
    exact h_no ⟨φ, hφ_test, hni⟩
  have hball_sub : ball c rIn ⊆ U :=
    (ball_subset_ball (hrIn_lt.trans hrOut_lt).le).trans hball
  have hInt_ball : IntegrableOn (fun x => pairing (F x) (jac φ x)) (ball c rIn) :=
    hInt.mono_set hball_sub
  have hpair (x : Space n) (hx : x ∈ ball c rIn) : pairing (F x) (jac φ x) = F x i j := by
    have hφ_eq : φ =ᶠ[𝓝 x] (L : Space n → Space n) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy =>
        show η y • L y = L y by
          rw [η.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
    have hfderiv : fderiv ℝ φ x = L := by
      rw [hφ_eq.fderiv_eq, L.fderiv]
    have hjac (i' j' : Fin n) : jac φ x i' j' = basisVec j' j * basisVec i i' := by
      unfold jac
      rw [Matrix.of_apply, hfderiv, hL_apply, PiLp.smul_apply, smul_eq_mul]
    unfold pairing
    refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_).trans ?_
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [hjac i' j', basisVec_ne hi', mul_zero, mul_zero]
    · refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) ?_).trans ?_
      · intro j' _ hj'
        rw [hjac i j', basisVec_ne (Ne.symm hj'), zero_mul, mul_zero]
      · rw [hjac i j, basisVec_self j, basisVec_self i, mul_one, mul_one]
  have hInt_F : IntegrableOn (fun x => F x i j) (ball c rIn) :=
    hInt_ball.congr_fun (fun x hx => hpair x hx) measurableSet_ball
  exact ⟨ball c rIn, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hrIn_pos), hInt_F⟩

end Elastic
