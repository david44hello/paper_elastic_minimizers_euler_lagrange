-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Area

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

theorem compact_square : IsCompact (closure square) := by
  refine (isCompact_closedBall (0 : Space 2) 2).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro x hx
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  obtain ⟨h₀,h₁⟩ := hx
  rw [abs_lt] at h₀ h₁
  constructor
  · norm_num
  · nlinarith [h₀.1, h₀.2, h₁.1, h₁.2]

def core (y : Field 2) : Set (Space 2) :=
  closure square ∩ {x | |y.val x 0| ≤ 1/4} ∩ {x | |x 1| ≤ 1/2}

theorem core_compact {y : Field 2} (hy : ContinuousOn y.val (closure square)) :
    IsCompact (core y) := by
  have h : ContinuousOn (fun x => |y.val x 0|) (closure square) :=
    (show Continuous (fun v : Space 2 => |v 0|) by fun_prop).comp_continuousOn hy
  have hh := isClosed_closure.isClosed_le h (continuousOn_const (c := (1:ℝ)/4))
  refine compact_square.of_isClosed_subset (hh.inter (isClosed_le ?_ continuous_const))
    ((inter_subset_left).trans inter_subset_left)
  fun_prop

theorem core_inside {y : Field 2} (he : EqOn y.val datum (frontier square)) :
    core y ⊆ square := by
  intro x hx
  by_contra h
  have hfr : x ∈ frontier square := ⟨hx.1.1, fun hx' => h (interior_subset hx')⟩
  have hp : |y.val x 0| ≤ 1/4 := hx.1.2
  rw [he hfr] at hp
  change |x 0| ≤ 1/4 at hp
  exact h ⟨hp.trans_lt (by norm_num), (show |x 1| ≤ 1/2 from hx.2).trans_lt (by norm_num)⟩

theorem horizontal_crossing {y : Field 2} (hy : ContinuousOn y.val (closure square))
    (he : EqOn y.val datum (frontier square)) {t : ℝ} (ht : |t| < 1/4)
    {v : ℝ} (hv : v ∈ Icc (-(1/2 : ℝ)) (1/2)) :
    ∃ x ∈ core y ∩ {x | y.val x 0 = t}, x 1 = v := by
  let g := fun u : ℝ => (!₂[u, v] : Space 2)
  have hg : Continuous g := by unfold g; fun_prop
  have hv' := abs_le.mpr hv
  have hsub : MapsTo g (Ioo (-1) 1) square :=
    fun _ hu => ⟨abs_lt.mpr hu, hv'.trans_lt (by norm_num)⟩
  have hcl := hsub.closure hg
  rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hcl
  have hside : ∀ u ∈ Icc (-1 : ℝ) 1, |u| = 1 → y.val (g u) 0 = u := by
    intro u hu hu'
    have hfr : g u ∈ frontier square := by
      refine ⟨hcl hu, fun hx => ?_⟩
      exact hu'.not_lt (show |u| < 1 from (interior_subset hx).1)
    rw [he hfr]
    rfl
  have hc : ContinuousOn (fun u => y.val (g u) 0) (Icc (-1) 1) :=
    (show Continuous (fun x : Space 2 => x 0) by fun_prop).comp_continuousOn
      (hy.comp hg.continuousOn hcl)
  have hi := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) hc
  have hleft := hside (-1) (by norm_num) (by norm_num)
  have hright := hside 1 (by norm_num) (by norm_num)
  simp only [hleft, hright] at hi
  obtain ⟨u,hu,htu⟩ := hi (show t ∈ Icc (-1:ℝ) 1 from abs_le.mp (ht.le.trans (by norm_num)))
  change y.val (g u) 0 = t at htu
  refine ⟨g u, ⟨⟨⟨hcl hu, ?_⟩, hv'⟩, htu⟩, rfl⟩
  exact (show |y.val (g u) 0| ≤ 1/4 by rw [htu]; exact ht.le)

theorem level_long {y : Field 2} (hy : ContinuousOn y.val (closure square))
    (he : EqOn y.val datum (frontier square)) (t : ℝ) (ht : |t| < 1/4) :
    1 ≤ level y (core y) t univ := by
  let π₂ : Space 2 → ℝ := fun x => x 1
  let E := core y ∩ {x | y.val x 0 = t}
  have h : LipschitzWith 1 π₂ := by
    intro x y
    simpa only [ENNReal.coe_one, one_mul] using PiLp.edist_apply_le x y 1
  have hsub : Icc (-(1/2:ℝ)) (1/2) ⊆ π₂ '' E :=
    fun _ hv => horizontal_crossing hy he ht hv
  have hle := (measure_mono hsub).trans (h.hausdorffMeasure_image_le (d := 1) zero_le_one E)
  rw [level, Measure.restrict_apply_univ]
  norm_num [Real.volume_Icc, E] at hle
  exact hle

end Elastic
