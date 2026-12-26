-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.MakeExterior
public import Elastic.Coordinates
public import Elastic.PolarBounds

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff PeriodPair
namespace Elastic.Equianharmonic
open Trefoil (dilate shrink scale flow poly arcAngle)

/-- One of the two components is always a local holomorphic parameter.
At a zero of the derivative of the second component we use the first. -/
theorem chart_coordinates {c d z : ℂ} (h : Normalization c d) (hz : z ∉ periods.lattice) :
    CoordinatesAt (chart c d) z := by
  have hc := analyticOnNhd_chart c d z hz
  refine ⟨hc.contDiffAt.restrict_scalars ℝ,?_⟩
  by_cases hp : ℘'[periods] z = 0
  · have hq : ℘[periods] z ≠ 0 := by
      intro he
      have hne := poly_chart h hz
      simp [Trefoil.poly,chart,hp,he] at hne
    have hd : HasDerivAt (fun x => (chart c d x).1) (c*(6*℘[periods] z^2)) z := by
      have he := (periods.hasDerivAt_derivWeierstrassP hz).const_mul c
      rw [g₂_eq_zero,zero_div,sub_zero] at he
      exact he
    have h₁ : ContDiffAt ℂ ∞ (fun x => (chart c d x).1) z :=
      contDiffAt_fst.comp _ hc.contDiffAt
    obtain ⟨g,hg,he⟩ := smooth_scalar_inverse h₁ hd
      (mul_ne_zero h.left_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hq)))
    exact ⟨g ∘ Prod.fst,(hg.restrict_scalars ℝ).comp _ contDiffAt_fst,he⟩
  · have hd : HasDerivAt (fun x => (chart c d x).2) (d * ℘'[periods] z) z :=
      (periods.hasDerivAt_weierstrassP hz).const_mul d
    have h₂ : ContDiffAt ℂ ∞ (fun x => (chart c d x).2) z :=
      contDiffAt_snd.comp _ hc.contDiffAt
    obtain ⟨g,hg,he⟩ := smooth_scalar_inverse h₂ hd (mul_ne_zero h.right_ne_zero hp)
    exact ⟨g ∘ Prod.snd,(hg.restrict_scalars ℝ).comp _ contDiffAt_snd,he⟩

namespace FlatChart
variable (A : FlatChart) {z : ℂ}

theorem param_coordinates (hz : A.G z ∉ periods.lattice) : CoordinatesAt A.param z :=
  (chart_coordinates A.norm hz).comp
    (show CoordinatesAt A.G z from ⟨A.smoothInv.contDiffAt,A.H,A.smooth.contDiffAt,
      Eventually.of_forall A.rev⟩)

theorem point_mem (hz : A.G z ∉ periods.lattice) : A.point z ∈ Trefoil.fibre univ :=
  Trefoil.dilate_scale_mem_fibre ⟨poly_chart A.norm hz,mem_univ _⟩

theorem near_regular (hz : A.G z ∉ periods.lattice) :
    ∀ᶠ y in 𝓝 z, A.G y ∉ periods.lattice :=
  A.smoothInv.continuous.continuousAt.eventually
    (periods.isClosed_lattice.isOpen_compl.mem_nhds hz)

theorem point_coordinates (hz : A.G z ∉ periods.lattice) : CoordinatesAt A.point z := by
  have hm := A.point_mem hz
  have hne := (Trefoil.fibre_subset_region _ hm).2.1
  have h0 : A.param z ≠ 0 := Trefoil.ne_zero_of_poly (by
    change Trefoil.poly (chart A.c A.d (A.G z)) ≠ 0
    rw [poly_chart A.norm hz]; exact one_ne_zero)
  apply (A.param_coordinates hz).comp_of_left
    (g := fun x => dilate (scale x) x) (ψ := fun y => dilate (shrink y) y)
  · exact Trefoil.contDiff_dilate.contDiffAt.comp _ ((Trefoil.contDiffAt_scale h0).prodMk
      contDiffAt_id)
  · exact Trefoil.contDiff_dilate.contDiffAt.comp _ ((Trefoil.contDiffAt_shrink hne).prodMk
      contDiffAt_id)
  · filter_upwards [A.near_regular hz] with y hy
    have hc : A.param y ∈ Trefoil.curve univ := ⟨poly_chart A.norm hy,mem_univ _⟩
    exact congrArg Subtype.val ((Trefoil.radialHomeo _).apply_symm_apply ⟨_,hc⟩)

def plate (q : ℂ × ℝ) := flow q.2 (A.point q.1)

theorem plate_coordinates (hz : A.G z ∉ periods.lattice) (t : ℝ) :
    CoordinatesAt A.plate (z,t) := by
  have hi : t ∈ Ioo (t-Real.pi) (t+Real.pi) := ⟨sub_lt_self _ Real.pi_pos,lt_add_of_pos_right _ Real.pi_pos⟩
  have hx := Trefoil.flow_mem_arc (A.point_mem hz) hi
  rw [Trefoil.arc_eq] at hx
  have hp := Trefoil.contDiffAt_arcAngle hx.2
  apply ((A.point_coordinates hz).prod_id t).comp_of_left
    (g := fun x => flow x.2 x.1)
    (ψ := fun y => (flow (-arcAngle t y) y, arcAngle t y))
  · exact Trefoil.contDiff_flow.contDiffAt.comp _ (contDiffAt_snd.prodMk contDiffAt_fst)
  · exact (Trefoil.contDiff_flow.contDiffAt.comp _ (hp.neg.prodMk contDiffAt_id)).prodMk hp
  · filter_upwards [(continuous_fst.tendsto (z,t)).eventually (A.near_regular hz),
      (continuous_snd.tendsto (z,t)).eventually (isOpen_Ioo.eventually_mem hi)] with y hy hy'
    have he := Trefoil.arcAngle_flow (t₀ := t) (A.point_mem hy) (t := y.2) ⟨hy'.1,hy'.2.le⟩
    change (flow (-arcAngle t (flow y.2 (A.point y.1))) (flow y.2 (A.point y.1)),
      arcAngle t (flow y.2 (A.point y.1))) = (A.point y.1,y.2)
    rw [he,Trefoil.flow_neg_flow]

end FlatChart
end Elastic.Equianharmonic
