-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Attachment

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Exterior
open SphereCoords Trefoil
variable {b : ℝ} (E : Exterior b) (J : Interpolation) {z w z' w' : ℂ}

def modulus (u : ℝ) := E.W / E.ε * (J.L u / u)

theorem modulus_anti : StrictAntiOn (E.modulus J) (Ioo 0 1) :=
  fun _ hx _ hy h => mul_lt_mul_of_pos_left (J.anti hx hy h) (div_pos E.W_pos E.pos)

theorem modulus_R : E.modulus J E.R = 1 := by
  rw [modulus,J.finish _ E.R_half.le,mul_div_cancel_left₀ _ E.R_pos.ne',
    div_mul_eq_mul_div,← E.ε_eq, div_self E.pos.ne']

theorem modulus_bound {u : ℝ} (hu : 0 < u) (hr : u ≤ E.R) :
    1 ≤ E.modulus J u := by
  rw [← E.modulus_R J]
  exact (E.modulus_anti J).antitoneOn ⟨hu,hr.trans_lt E.R_lt⟩ ⟨E.R_pos,E.R_lt⟩ hr

theorem modulus_onto {a : ℝ} (ha : 1 ≤ a) :
    ∃ u ∈ Ioc 0 E.R, E.modulus J u = a := by
  let f := fun u => E.W / E.ε * J.L u - a*u
  have hf : Continuous f := (continuous_const.mul J.smooth.continuous).sub
    (continuous_const.mul continuous_id)
  have hp : 0 < f 0 := by
    simpa [f] using E.weight_pos J (le_refl _) E.R_pos.le
  have hr : f E.R ≤ 0 := by
    have e := E.modulus_R J
    rw [modulus,← mul_div_assoc,div_eq_iff E.R_pos.ne',one_mul] at e
    unfold f
    rw [e]
    exact sub_nonpos.mpr (le_mul_of_one_le_left E.R_pos.le ha)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' E.R_pos.le hf.continuousOn
    (show (0:ℝ) ∈ Icc (f E.R) (f 0) from ⟨hr,hp.le⟩)
  have hu' := hu.1.lt_of_ne (by rintro rfl; exact hp.ne' he)
  refine ⟨u,⟨hu',hu.2⟩,?_⟩
  rw [modulus,← mul_div_assoc,div_eq_iff hu'.ne']
  exact sub_eq_zero.mp he

theorem pack_dir (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) :
    dir (E.pack J z w).1 = dir z ∧ dir (E.pack J z w).2 = w := by
  have hn : (z,((E.W/E.ε*J.L ‖z‖:ℝ):ℂ)*w) ≠ (0:Pair) :=
    fun e => E.pack_ne J hz hw (congrArg Prod.snd e)
  rw [pack,dir_unit_fst hn,dir_unit_snd hn]
  exact ⟨rfl,(dir_mul (E.weight_pos J (norm_nonneg _) hz) w).trans (dir_of_unit hw)⟩

theorem pack_ratio (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) :
    ratio (E.pack J z w) = E.modulus J ‖z‖ := by
  have hn : (z,((E.W/E.ε*J.L ‖z‖:ℝ):ℂ)*w) ≠ (0:Pair) :=
    fun e => E.pack_ne J hz hw (congrArg Prod.snd e)
  rw [pack,ratio_unit hn,ratio,modulus]
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (E.weight_pos J (norm_nonneg _) hz).le,hw,mul_one,mul_div_assoc]

theorem pack_zero : (E.pack J z w).1 = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hn
    exact unit_fst_ne (x := (z, ((E.W / E.ε * J.L ‖z‖ : ℝ) : ℂ) * w)) hn h
  · rintro rfl
    simp [pack,SphereCoords.unit]

theorem pack_inj (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1)
    (hz' : ‖z'‖ ≤ E.R) (hw' : ‖w'‖ = 1) (he : E.pack J z w = E.pack J z' w') :
    z = z' ∧ w = w' := by
  obtain ⟨h₁,h₂⟩ := E.pack_dir J hz hw
  rw [he] at h₁ h₂
  obtain ⟨h₃,h₄⟩ := E.pack_dir J hz' hw'
  refine ⟨?_,h₂.symm.trans h₄⟩
  have e0 : z = 0 ↔ z' = 0 := by rw [← E.pack_zero J (w := w),he,E.pack_zero]
  by_cases h : z = 0
  · exact h.trans (e0.mp h).symm
  have h' := e0.not.mp h
  have heq := E.pack_ratio J hz hw
  rw [he,E.pack_ratio J hz' hw'] at heq
  have en := (E.modulus_anti J).injOn
    ⟨norm_pos_iff.mpr h',hz'.trans_lt E.R_lt⟩ ⟨norm_pos_iff.mpr h,hz.trans_lt E.R_lt⟩ heq
  calc
    z = (‖z‖:ℂ)*dir z := (dir_cancel h).symm
    _ = (‖z'‖:ℂ)*dir z' := by rw [en,← h₁,h₃]
    _ = z' := dir_cancel h'

theorem outside_inj {x y : region (Ici E.ε)} (hx : (E.outside J x).1 ≠ 0)
    (he : E.outside J x = E.outside J y) : x = y := by
  obtain ⟨hd,hc⟩ := E.pack_inj J (E.disk_le x) (E.norm_circle x)
    (E.disk_le y) (E.norm_circle y) he
  have hn : E.P ≠ 0 := norm_ne_zero_iff.mp (E.norm_P.trans_ne one_ne_zero)
  have eq : E.Y x = E.Y y := Prod.ext (Subtype.ext (mul_left_cancel₀ hn hd)) (Subtype.ext hc)
  rcases E.isFibreMap.descent_eq_iff.mp eq with h|⟨h,-⟩
  · exact h
  · exfalso
    apply hx
    apply (E.pack_zero J).mpr
    have hz : (E.Y x).1.val = 0 := by
      change x ∈ E.Y ⁻¹' core E.R
      rwa [E.Y_core]
    rw [disk,hz,mul_zero]

theorem disk_circle_onto (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) :
    ∃ x, E.disk x = z ∧ E.circle x = w := by
  have hn : E.P ≠ 0 := norm_ne_zero_iff.mp (E.norm_P.trans_ne one_ne_zero)
  have hm : z / E.P ∈ closedBall (0:ℂ) E.R := by
    rwa [mem_closedBall_zero_iff,norm_div,E.norm_P,div_one]
  have hc : w ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.mpr hw
  obtain ⟨x,hx⟩ := E.Y_surj (⟨_,hm⟩,⟨_,hc⟩)
  refine ⟨x,?_,?_⟩
  · rw [disk,hx]
    exact mul_div_cancel₀ _ hn
  · rw [circle,hx]

theorem pack_at_zero (hw : ‖w‖ = 1) : E.pack J 0 w = (0,w) := by
  have hz : ‖(0:ℂ)‖ ≤ E.R := by simpa using E.R_pos.le
  have h : (E.pack J 0 w).1 = 0 := (E.pack_zero J).mpr rfl
  have he := (E.pack_dir J hz hw).2
  have hm := E.pack_mem J hz hw
  change ‖(E.pack J 0 w).1‖ ^ 2 + ‖(E.pack J 0 w).2‖ ^ 2 = 1 at hm
  rw [h,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hm
  have h1 : ‖(E.pack J 0 w).2‖ = 1 := by nlinarith [norm_nonneg (E.pack J 0 w).2]
  exact Prod.ext h ((dir_of_unit h1).symm.trans he)

theorem pack_onto {y : Pair} (hy : y ∈ threeSphere) (h1 : y.1 ≠ 0) (h2 : y.2 ≠ 0)
    {u : ℝ} (hu : u ∈ Ioc 0 E.R) (he : E.modulus J u = ratio y) :
    E.pack J (u * dir y.1) (dir y.2) = y := by
  have hn : ‖(u:ℂ)*dir y.1‖ = u := by
    rw [norm_mul,dir_norm h1,mul_one,Complex.norm_real,Real.norm_of_nonneg hu.1.le]
  have h0 : (u:ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
  have h' : (dir y.1,normal y) ≠ (0:Pair) := by
    intro e
    have e' : dir y.1 = 0 := congrArg Prod.fst e
    simpa [e'] using dir_norm h1
  refine Eq.trans ?_ (normal_form hy h1)
  refine unit_rescale hu.1 h' rfl ?_
  change ((E.W/E.ε * J.L ‖(u:ℂ)*dir y.1‖ : ℝ) : ℂ) * dir y.2 = (u:ℂ)*normal y
  rw [hn]
  have e : E.W/E.ε * J.L u = u * (‖y.2‖ / ‖y.1‖) := by
    rw [modulus,← mul_div_assoc,div_eq_iff hu.1.ne',mul_comm (ratio y)] at he
    exact he
  rw [e,normal]
  push_cast
  have hv : (‖y.2‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h2
  have hw : (‖y.1‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h1
  unfold dir
  field_simp

theorem onto_sphere {y : Pair} (hy : y ∈ threeSphere) :
    ∃ x ∈ threeSphere, E.collapse J x = y := by
  have aux {z w : ℂ} (hz : ‖z‖ ≤ E.R) (hw : ‖w‖ = 1) (he : E.pack J z w = y) :
      ∃ x ∈ threeSphere, E.collapse J x = y := by
    obtain ⟨x,hx,hx'⟩ := E.disk_circle_onto hz hw
    exact ⟨x,x.2.1,by rw [E.at_exterior J x,outside,hx,hx',he]⟩
  by_cases h1 : y.1 = 0
  · have h2 : ‖y.2‖ = 1 := by
      change ‖y.1‖^2 + ‖y.2‖^2 = 1 at hy
      rw [h1,norm_zero] at hy
      nlinarith [norm_nonneg y.2]
    refine aux (z := 0) (by simpa using E.R_pos.le) h2 ?_
    rw [E.pack_at_zero J h2,← h1]
  rcases le_or_gt (ratio y) 1 with hr|hr
  · exact ⟨_,(E.unroll_spec h1 hr).1.1,E.collapse_unroll J hy h1 hr⟩
  have h2 : y.2 ≠ 0 := fun h => by norm_num [ratio,h] at hr
  obtain ⟨u,hu,he⟩ := E.modulus_onto J hr.le
  refine aux (z := (u:ℂ)*dir y.1) ?_ (dir_norm h2) (E.pack_onto J hy h1 h2 hu he)
  rw [norm_mul,dir_norm h1,mul_one,Complex.norm_real,Real.norm_of_nonneg hu.1.le]
  exact hu.2

theorem outside_ratio (x : region (Ici E.ε)) (hn : (E.outside J x).1 ≠ 0) :
    1 ≤ ratio (E.outside J x) := by
  rw [outside,E.pack_ratio J (E.disk_le x) (E.norm_circle x)]
  exact E.modulus_bound J (norm_pos_iff.mpr fun h => hn ((E.pack_zero J).mpr h)) (E.disk_le x)

theorem strict_inside {x : Pair} (hx : x ∈ threeSphere) (he : x ∉ region (Ici E.ε)) :
    E.unroll (E.collapse J x) = x ∧ ratio (E.collapse J x) < 1 := by
  have hl : ‖poly x‖ < E.ε := lt_of_not_ge fun h =>
    he ⟨hx,norm_pos_iff.mp (E.pos.trans_le h),h⟩
  have ht : x ∈ tube tubeRadius := ⟨hx,hl.le.trans E.tube_size.le⟩
  rw [E.at_tube J ⟨hx,hl.le.trans E.ε_lt.le⟩,E.unroll_inside ht,E.inside_ratio ht]
  exact ⟨rfl,(div_lt_one E.pos).mpr hl⟩

theorem collapse_injective {x y : Pair} (hx : x ∈ threeSphere) (hy : y ∈ threeSphere)
    (hn : (E.collapse J x).1 ≠ 0) (he : E.collapse J x = E.collapse J y) : x = y := by
  have hn' : (E.collapse J y).1 ≠ 0 := he ▸ hn
  by_cases h : x ∈ region (Ici E.ε)
  · rw [collapse,dite_eq_left h] at hn he
    by_cases h' : y ∈ region (Ici E.ε)
    · rw [collapse,dite_eq_left h'] at he
      exact congrArg Subtype.val (E.outside_inj J hn he)
    · have hlt := (E.strict_inside J hy h').2
      rw [← he] at hlt
      exact ((E.outside_ratio J _ hn).not_gt hlt).elim
  · obtain ⟨h₁,h₂⟩ := E.strict_inside J hx h
    rw [he] at h₁ h₂
    by_cases h' : y ∈ region (Ici E.ε)
    · rw [collapse,dite_eq_left h'] at hn' h₂
      exact ((E.outside_ratio J _ hn').not_gt h₂).elim
    · exact h₁.symm.trans (E.strict_inside J hy h').1

theorem knot_iff {x : Pair} (hx : x ∈ threeSphere) :
    (E.collapse J x).2 = 0 ↔ x ∈ knot := by
  by_cases h : x ∈ region (Ici E.ε)
  · rw [collapse,dite_eq_left h]
    have hn : (E.outside J ⟨x,h⟩).2 ≠ 0 := unit_snd_ne (E.pack_ne J (E.disk_le _) (E.norm_circle _))
    exact iff_of_false hn (fun he => h.2.1 he.2)
  · have hl : ‖poly x‖ < E.ε := lt_of_not_ge fun ht =>
      h ⟨hx,norm_pos_iff.mp (E.pos.trans_le ht),ht⟩
    have hn := length_ne (E.inside_nonzero (x := x) ⟨hx,hl.le.trans E.tube_size.le⟩)
    rw [E.at_tube J ⟨hx,hl.le.trans E.ε_lt.le⟩]
    simp [inside,SphereCoords.unit,div_eq_zero_iff,hn,E.ε_ne,knot,hx]

end Elastic.Exterior
