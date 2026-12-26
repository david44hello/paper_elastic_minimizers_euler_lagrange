-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PullCell
public import Elastic.Barrel

@[expose] public section
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.DentChart
open SphereCoords (Pair dir normal)
open Trefoil (threeSphere)

/-! A single smooth ball in the complement of the target core. In the chart
of the complementary solid torus it is long in the angular direction. The
flat parts of its ends give the two faces at the gap. -/

def place (q : ℝ × ℂ) := SphereCoords.unit (-cis q.1,q.2)

theorem unit_ne (t : ℝ) : -cis t ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem pair_ne (q : ℝ × ℂ) : (-cis q.1,q.2) ≠ (0:Pair) :=
  fun e => unit_ne _ (congrArg Prod.fst e)

theorem mem (q : ℝ × ℂ) : place q ∈ threeSphere := SphereCoords.unit_mem (pair_ne q)
theorem avoids (q : ℝ × ℂ) : (place q).1 ≠ 0 := SphereCoords.unit_fst_ne (unit_ne _)

theorem coords (q : ℝ × ℂ) : (dir (place q).1,normal (place q)) = (-cis q.1,q.2) :=
  ConnectedTarget.coords_unit (x := (-cis q.1,q.2)) (by rw [norm_neg,norm_cis])

theorem place_dir (q : ℝ × ℂ) : dir (place q).1 = -cis q.1 := congrArg Prod.fst (coords q)
theorem place_normal (q : ℝ × ℂ) : normal (place q) = q.2 := congrArg Prod.snd (coords q)

theorem lift_point {y : Pair} (hy : y ∈ threeSphere) (hn : y.1 ≠ 0) {t : ℝ}
    (he : -cis t = dir y.1) : place (t,normal y) = y := by
  unfold place
  rw [he,SphereCoords.normal_form hy hn]

theorem coordinates (q : ℝ × ℂ) : CoordinatesAt place q := by
  obtain ⟨g,hg,he⟩ := cis_inverse q.1
  have hc : ContDiffAt ℝ ∞ place q := ContDiffAt.comp q (SphereCoords.unit_smooth (pair_ne q))
    (((cis_smooth.contDiffAt.comp q contDiffAt_fst).neg).prodMk contDiffAt_snd)
  have hn : -dir (place q).1 = cis q.1 := by rw [place_dir,neg_neg]
  rw [← hn] at hg
  have h₁ := (SphereCoords.dir_smooth (avoids q)).comp (place q) contDiffAt_fst
  refine ⟨hc,fun y => (g (-dir y.1),normal y),
    (hg.comp (place q) (f := fun y : Pair => -dir y.1) h₁.neg).prodMk
      (SphereCoords.normal_smooth (avoids q)),?_⟩
  filter_upwards [(continuous_fst.tendsto q).eventually he] with y hy
  simp only [place_dir,place_normal,neg_neg,hy]

def width (T : TargetFrame) := 6 + 4 * ‖normal T.D.pole‖
def middle (T : TargetFrame) := {q : ℝ × ℂ | |q.1| < 1 ∧ ‖q.2‖ < width T / 2}
def central (T : TargetFrame) := place '' middle T

theorem width_gt (T : TargetFrame) : 4 < width T := by
  unfold width; linarith [norm_nonneg (normal T.D.pole)]

theorem central_mem (T : TargetFrame) : central T ∈ 𝓝[threeSphere] T.D.pole := by
  let q := ((0:ℝ),normal T.D.pole)
  have he : place q = T.D.pole := lift_point T.D.pole_mem T.pole_ne
    (by rw [T.pole_dir]; simp [cis])
  have ho : IsOpen (middle T) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hq : q ∈ middle T := by
    change |(0:ℝ)| < 1 ∧ ‖normal T.D.pole‖ < width T / 2
    rw [abs_zero,width]
    exact ⟨one_pos,by linarith [norm_nonneg (normal T.D.pole)]⟩
  have h := SphereAtlas.image_mem (coordinates q)
    (by simp [Module.finrank_prod,Complex.finrank_real_complex]) (Eventually.of_forall mem)
    (ho.mem_nhds hq)
  rw [he] at h
  exact h

structure Shape (T : TargetFrame) (e : ℝ) (c : Space 3 → ℝ × ℂ) : Prop where
  angle : e ∈ Ioo (0:ℝ) 1
  inj : Function.Injective c
  coord : ∀ x, CoordinatesAt c x
  upper : ∀ x ∈ closedBall (0:Space 3) 1, |(c x).1| ≤ Real.pi - e
  sides : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ width T / 2 →
    (((t,w) ∈ c '' closedBall 0 1 ↔ |t| ≤ Real.pi-e) ∧
      ((t,w) ∈ c '' ball 0 1 ↔ |t| < Real.pi-e))

theorem shape_exists (T : TargetFrame) {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1) :
    ∃ c, Shape T e c := by
  obtain ⟨c,hi,hc,hu,hs⟩ := exists_barrel (width_gt T) he.1 he.2
  exact ⟨c,he,hi,hc,hu,hs⟩

namespace Shape
variable {T : TargetFrame} {e : ℝ} {c : Space 3 → ℝ × ℂ} (h : Shape T e c)
include h

theorem contains : central T ⊆ (place ∘ c) '' ball 0 1 := by
  rintro _ ⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩
  have hu : |t| < Real.pi-e := by
    have := h.angle.2
    change |t| < 1 at ht
    linarith [Real.pi_gt_three]
  rw [Set.image_comp]
  exact mem_image_of_mem _ ((h.sides t w (le_of_lt hw)).2.mpr hu)

theorem interior_angle {x : Space 3} (hx : x ∈ ball (0:Space 3) 1) :
    |(c x).1| < Real.pi - e := by
  have ho := isOpen_iff_mem_nhds.mpr (show ∀ q ∈ c '' ball 0 1, c '' ball 0 1 ∈ 𝓝 q by
    rintro _ ⟨p,hp,rfl⟩
    exact (h.coord p).image_mem (by simp [Space,Module.finrank_prod,Complex.finrank_real_complex])
      (isOpen_ball.mem_nhds hp))
  have he := ho.eventually_mem (mem_image_of_mem c hx)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp he
  have ha (u : ℝ) (hu : |u| < δ) : |(c x).1 + u| ≤ Real.pi-e := by
    have hm : ((c x).1 + u,(c x).2) ∈ ball (c x) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      simp [hu,hδ]
    obtain ⟨z,hz,hz'⟩ := hd _ hm
    have hb := h.upper z (ball_subset_closedBall hz)
    rwa [hz'] at hb
  have h₁ := (abs_le.mp (ha (δ/2) (by rw [abs_of_pos (half_pos hδ)]; linarith))).2
  have h₂ := (abs_le.mp (ha (-(δ/2)) (by rw [abs_neg,abs_of_pos (half_pos hδ)]; linarith))).1
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Shape
end Elastic.DentChart
