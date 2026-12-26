-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Construction
public import Elastic.NotBall

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Model
open Trefoil (threeSphere poly)
open SphereCoords (Pair normal ratio)
variable {b : ℝ} (M : Model b)

def merPoint (w : Circle) : Pair := SphereCoords.unit (1,(3/4:ℂ)*w)
theorem mer_aux (w : Circle) : ((1,(3/4:ℂ)*w) : Pair) ≠ 0 :=
  fun e => one_ne_zero (congrArg Prod.fst e)
theorem mer_mem (w : Circle) : merPoint w ∈ threeSphere := SphereCoords.unit_mem (mer_aux w)
theorem mer_fst (w : Circle) : (merPoint w).1 ≠ 0 := SphereCoords.unit_fst_ne one_ne_zero

theorem mer_normal (w : Circle) : normal (merPoint w) = (3/4:ℂ)*w := by
  rw [merPoint,SphereCoords.normal_unit (mer_aux w)]
  simp [normal]

theorem mer_ratio (w : Circle) : ratio (merPoint w) = 3/4 := by
  rw [← SphereCoords.norm_normal,mer_normal,norm_mul,Circle.norm_coe]
  norm_num

theorem mer_cont : Continuous merPoint := by
  have hc : Continuous (fun w : Circle => ((1,(3/4:ℂ)*w) : Pair)) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun w =>
    (SphereCoords.unit_smooth (mer_aux w)).continuousAt.comp
      (f := fun w : Circle => ((1,(3/4:ℂ)*w) : Pair)) hc.continuousAt

theorem mer_small (w : Circle) : ratio (merPoint w) ≤ 1 := by rw [mer_ratio]; norm_num

theorem mer_fixed (w : Circle) : M.T.D.f (merPoint w) = merPoint w :=
  M.T.fixed _ (mer_mem _) ((div_le_one (norm_pos_iff.mpr (mer_fst _))).mp (mer_small _))

theorem mer_ne (w : Circle) : merPoint w ≠ M.T.D.pole := fun e =>
  mer_fst w (congrArg Prod.fst (M.T.D.inj (mer_mem w) Stereo.pole_mem
    ((M.mer_fixed w).trans e)))

def meridian (w : Circle) := M.S.proj (M.E.unroll (merPoint w))

theorem unroll_ne (w : Circle) : M.E.unroll (merPoint w) ≠ M.S.pole := by
  intro he
  apply M.mer_ne w
  rw [← M.E.collapse_unroll M.J (mer_mem w) (mer_fst w) (mer_small w),he,M.pole]

theorem incl_meridian (w : Circle) : M.S.incl (M.meridian w) = M.E.unroll (merPoint w) :=
  M.S.incl_proj (M.E.unroll_spec (mer_fst w) (mer_small w)).1.1 (M.unroll_ne w)

theorem meridian_cont : Continuous M.meridian := by
  refine continuous_iff_continuousAt.mpr fun w => ?_
  have hc := M.S.proj_smooth (M.E.unroll_spec (mer_fst w) (mer_small w)).1.1 (M.unroll_ne w)
  exact hc.continuousAt.comp (f := M.E.unroll ∘ merPoint)
    ((M.E.unroll_smooth (mer_fst w) (mer_small w)).continuousAt.comp
      (f := merPoint) mer_cont.continuousAt)

theorem meridian_poly (w : Circle) :
    poly (M.S.incl (M.meridian w)) = ((M.E.ε:ℂ)*(3/4:ℂ))*w := by
  rw [M.incl_meridian,(M.E.unroll_spec (mer_fst w) (mer_small w)).2.2,mer_normal,mul_assoc]

theorem meridian_off (w : Circle) : M.Y (M.meridian w) ∉ tubeRegion := by
  intro he
  have h := M.T.incl_ratio he
  rw [M.incl_Y,M.incl_meridian,F,M.E.collapse_unroll M.J (mer_mem w) (mer_fst w) (mer_small w),
    mer_ratio] at h
  norm_num at h

theorem off_knot {x : Space 3} (h : M.Y x ∉ tubeRegion) : poly (M.S.incl x) ≠ 0 := by
  intro he
  have hn : x ∈ M.S.incl ⁻¹' Trefoil.knot := ⟨M.S.incl_mem _,he⟩
  rw [M.knot_eq] at hn
  obtain ⟨z,hz,rfl⟩ := hn
  rw [M.Y_g] at h
  exact h (core_inside_tube hz)

theorem no_ball {R : ℝ} (hr : ∀ w, M.Y (M.meridian w) ∈ ball (0:Space 3) R) :
    ¬ Nonempty ((M.Y ⁻¹' (ball 0 R \ tubeRegion)) ≃ₜ ball (0:Space 3) 1) := by
  exact not_homeomorph_ball_of_winding (U := M.Y ⁻¹' (ball 0 R \ tubeRegion))
    (f := poly ∘ M.S.incl) (Trefoil.continuous_poly.comp M.S.incl_smooth.continuous).continuousOn
    (fun x hx => M.off_knot hx.2) M.meridian_cont (fun w => ⟨hr w,M.meridian_off w⟩)
    M.meridian_poly

end Elastic.Model
