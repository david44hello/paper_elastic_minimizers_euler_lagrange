-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.ConeEstimate
public import Elastic.ConeDerivative
public import Elastic.ConeBound

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The quantitative form of Morrey's inequality on a ball. For a fixed ball and p > 3, a common bound on the integrals of
the p-th powers of the gradients gives a common Hölder constant. -/
def holderEstimate : Prop :=
  ∀ p : ℝ, 3 < p → ∀ R : ℝ, 0 < R → ∀ M : ℝ≥0∞, M < ⊤ →
    ∃ L : ℝ, 0 < L ∧ ∀ Y, globalField p Y → gradientEnergy (closedBall 0 R) p Y ≤ M →
      ∀ x ∈ closedBall (0 : Space 3) R, ∀ w ∈ closedBall (0 : Space 3) R,
        dist (Y.val x) (Y.val w) ≤ L * dist x w ^ (1-3/p)

theorem holderEstimate.modulus (morrey : holderEstimate) :
    uniformModulus := by
  intro p hp R hR M hM a ha
  obtain ⟨L,_,hL⟩ := morrey p hp R hR M hM
  have hα : 0 < 1-3/p := sub_pos.mpr ((div_lt_one (by linarith : 0 < p)).mpr hp)
  have hc : ContinuousAt (fun x : ℝ => L * x ^ (1-3/p)) 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα.le))
  have h0 : L * (0 : ℝ) ^ (1-3/p) < a := by rwa [Real.zero_rpow hα.ne',mul_zero]
  obtain ⟨κ,hκ,h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds h0))
  refine ⟨κ,hκ,?_⟩
  intro Y hY hE x hx w hw hd
  exact (hL Y hY hE x hx w hw).trans_lt
    (h (y := dist x w) (by simpa [Real.dist_eq,abs_of_nonneg dist_nonneg] using hd))

namespace Cone

/-- Morrey's inequality for the continuous representative of a field on a closed ball.
The estimate depends only on the exponent, ball and gradient energy bound. -/
theorem morrey : holderEstimate := by
  obtain ⟨φ,hφ,havg⟩ := exists_average
  intro p hp R hR M hM
  let α := 1-3/p
  have hα : 0 < α := sub_pos.mpr ((div_lt_one (by linarith : 0 < p)).mpr hp)
  obtain ⟨C,hC,hb⟩ := velocity_bound hφ hp hR hM
  refine ⟨6*C/α,by positivity,?_⟩
  intro Y hY hE x hx y hy
  by_cases hxy : x = y
  · subst y
    simp [show 1-3/p ≠ 0 from hα.ne']
  let r := dist x y / 2
  have hr : 0 < r := half_pos (dist_pos.mpr hxy)
  obtain ⟨c,hx',hy',hc⟩ := common_ball hR hx hy
  have hpoint (i : Fin 3) (w : V) (hw : w ∈ closedBall 0 R) (hw' : dist w c ≤ 4*r) :
      |avg φ (fun v => Y.val v i) w c r 1 - Y.val w i| ≤ C * r ^ α / α := by
    let u := fun v => Y.val v i
    let g := fun v j => Y.grad v i j
    have hu : Continuous u :=
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp hY.1
    have hg : ∀ j, LocallyIntegrable (fun v => g v j) volume :=
      fun j => locallyIntegrable_iff.mpr (fun K hK => grad_integrable_compact hp hY K hK i j)
    have hwk : ∀ j, weakPartial univ u (fun v => g v j) j :=
      fun j ψ hψ => hY.2.1 ψ hψ i j
    have hh := increment_abs (g := velocity φ g w c r) (B := C * r ^ α)
      hα (avg_continuous hφ hu w c r)
      (fun t ht => avg_hasDerivAt hφ hu hg hwk w c hr ht.1) (fun t ht => by
        rw [show α - 1 = -(3/p) by unfold α; ring]
        exact hb Y hY hE i w c r t hw hw' hc hr ht.1 ht.2.le)
    rw [avg_start havg] at hh
    exact hh
  have hex (i : Fin 3) : |(Y.val x - Y.val y) i| ≤ 2 * (C * r ^ α / α) := by
    have h₁ := hpoint i x hx hx'
    have h₂ := hpoint i y hy hy'
    rw [avg_end x y] at h₁
    change |Y.val x i - Y.val y i| ≤ _
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  rw [dist_eq_norm (Y.val x)]
  refine (Elastic.norm_le_sum (Y.val x - Y.val y)).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hex i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr' : r ≤ dist x y := half_le_self dist_nonneg
  calc
    _ = 6 * C / α * r ^ α := by push_cast; ring
    _ ≤ 6 * C / α * dist x y ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hr' hα.le) (by positivity)

end Cone
end Elastic
