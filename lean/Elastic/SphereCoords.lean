-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.TrefoilSmooth

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.SphereCoords
open Trefoil (threeSphere)

def length (x : Pair) := √(‖x.1‖^2+‖x.2‖^2)
def unit (x : Pair) : Pair := (x.1 / (length x : ℂ), x.2 / (length x : ℂ))

variable {x y : Pair}

theorem length_pos (hx : x ≠ 0) : 0 < length x := by
  unfold length
  rcases ne_or_eq x.1 0 with h|h
  · have := norm_pos_iff.mpr h; positivity
  · have := norm_pos_iff.mpr (show x.2 ≠ 0 from fun e => hx (Prod.ext h e))
    positivity

theorem length_ne (hx : x ≠ 0) : (length x : ℂ) ≠ 0 := by exact_mod_cast (length_pos hx).ne'

theorem sphere_ne (hx : x ∈ threeSphere) : x ≠ 0 := by
  rintro rfl
  simp [threeSphere] at hx

theorem length_sphere (hx : x ∈ threeSphere) : length x = 1 := by
  rw [length,show ‖x.1‖^2+‖x.2‖^2=1 from hx,Real.sqrt_one]

theorem unit_sphere (hx : x ∈ threeSphere) : unit x = x := by simp [unit,length_sphere hx]

theorem unit_fst (hx : x ≠ 0) : ‖(unit x).1‖ = ‖x.1‖ / length x := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg (length_pos hx).le]

theorem unit_snd (hx : x ≠ 0) : ‖(unit x).2‖ = ‖x.2‖ / length x := by
  rw [unit,norm_div,Complex.norm_real,Real.norm_of_nonneg (length_pos hx).le]

theorem unit_mem (hx : x ≠ 0) : unit x ∈ threeSphere := by
  change ‖(unit x).1‖ ^ 2 + ‖(unit x).2‖ ^ 2 = 1
  rw [unit_fst hx,unit_snd hx,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ (length_pos hx).ne'),
    one_mul,length,Real.sq_sqrt (by positivity)]

theorem unit_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ unit x := by
  have hn : ‖x.1‖^2+‖x.2‖^2 ≠ 0 := fun h => (length_pos hx).ne' (by simp [length,h])
  have hl : ContDiffAt ℝ ∞ length x :=
    ((contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)).contDiffAt.sqrt hn
  have hi := (Complex.ofRealCLM.contDiff.contDiffAt.comp x hl).inv (length_ne hx)
  unfold unit
  simp only [div_eq_mul_inv]
  exact (contDiffAt_fst.mul hi).prodMk (contDiffAt_snd.mul hi)

theorem unit_rescale {a : ℝ} (ha : 0 < a) (_hx : x ≠ 0)
    (h1 : y.1 = (a:ℂ)*x.1) (h2 : y.2 = (a:ℂ)*x.2) : unit y = unit x := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hl : length y = a * length x := by
    unfold length
    rw [h1,h2,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,
      mul_pow,mul_pow,← mul_add,Real.sqrt_mul (by positivity),Real.sqrt_sq ha.le]
  simp only [unit,h1,h2,hl,Complex.ofReal_mul,mul_div_mul_left _ _ hn]

/-- The angular and transverse coordinates where the first complex component is nonzero. -/
def dir (z : ℂ) := z / (‖z‖:ℂ)
def normal (x : Pair) := x.2 / (‖x.1‖:ℂ)
def ratio (x : Pair) := ‖x.2‖ / ‖x.1‖

theorem dir_norm {z : ℂ} (hz : z ≠ 0) : ‖dir z‖ = 1 := by
  rw [dir,norm_div, Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr hz)]

theorem dir_cancel {z : ℂ} (hz : z ≠ 0) : (‖z‖:ℂ)*dir z = z :=
  mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)

theorem dir_mul {a : ℝ} (ha : 0 < a) (z : ℂ) : dir (a*z) = dir z := by
  have hn : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [dir,norm_mul, Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.ofReal_mul,
    mul_div_mul_left _ _ hn]
  rfl

theorem dir_unit_fst (hx : x ≠ 0) : dir (unit x).1 = dir x.1 := by
  rw [unit,div_eq_inv_mul,← Complex.ofReal_inv,dir_mul (inv_pos.mpr (length_pos hx))]

theorem dir_unit_snd (hx : x ≠ 0) : dir (unit x).2 = dir x.2 := by
  change dir (x.2 / (length x : ℂ)) = _
  rw [div_eq_inv_mul,← Complex.ofReal_inv,dir_mul (inv_pos.mpr (length_pos hx))]

theorem normal_unit (hx : x ≠ 0) : normal (unit x) = normal x := by
  rw [normal,unit_fst hx,Complex.ofReal_div]
  exact div_div_div_cancel_right₀ (length_ne hx) x.2 _

theorem ratio_unit (hx : x ≠ 0) : ratio (unit x) = ratio x := by
  rw [ratio,unit_fst hx,unit_snd hx]
  exact div_div_div_cancel_right₀ (length_pos hx).ne' _ _

theorem norm_normal (x : Pair) : ‖normal x‖ = ratio x := by
  rw [normal,norm_div,Complex.norm_real,norm_norm]; rfl

theorem normal_form (hx : x ∈ threeSphere) (h1 : x.1 ≠ 0) :
    unit (dir x.1,normal x) = x := by
  have hn : (‖x.1‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h1
  have h0 : (dir x.1,normal x) ≠ (0:Pair) := by
    intro h
    have h' : dir x.1 = 0 := congrArg Prod.fst h
    simpa [h'] using dir_norm h1
  exact (unit_rescale (y := x) (norm_pos_iff.mpr h1) h0
    (dir_cancel h1).symm (mul_div_cancel₀ _ hn).symm).symm.trans (unit_sphere hx)

theorem dir_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ dir z := by
  have hn : ContDiffAt ℝ ∞ (fun z : ℂ => (‖z‖:ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_id.norm ℝ hz)
  unfold dir
  simp only [div_eq_mul_inv]
  exact contDiffAt_id.mul (hn.inv (by exact_mod_cast norm_ne_zero_iff.mpr hz))

theorem normal_smooth (h1 : x.1 ≠ 0) : ContDiffAt ℝ ∞ normal x := by
  have hn : ContDiffAt ℝ ∞ (fun x : Pair => (‖x.1‖:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.norm ℝ h1)
  unfold normal
  simp only [div_eq_mul_inv]
  exact contDiffAt_snd.mul (hn.inv (by exact_mod_cast norm_ne_zero_iff.mpr h1))

theorem dir_of_unit {z : ℂ} (h : ‖z‖ = 1) : dir z = z := by simp [dir,h]

theorem unit_fst_ne (hx : x.1 ≠ 0) : (unit x).1 ≠ 0 :=
  div_ne_zero hx (length_ne fun e => hx (congrArg Prod.fst e))

theorem unit_snd_ne (hx : x.2 ≠ 0) : (unit x).2 ≠ 0 :=
  div_ne_zero hx (length_ne fun e => hx (congrArg Prod.snd e))

end Elastic.SphereCoords
