-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Heights
public import Elastic.Inputs.Published

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

def proj (x : Space 3) : Space 2 := !₂[x 0, x 1]

def cyl (z : Space 2) (v : Space 3) : ℝ × ℝ := (v 2, dist (proj v) z)

/-- The derivative of the radius is the radial unit vector away from the axis. -/
def radial (z : Space 2) (v : Space 3) : Space 2 :=
  ‖proj v - z‖⁻¹ • (proj v - z)

def circleJac (y : Field 3) (z : Space 2) (x : Space 3) : ℝ≥0∞ :=
  let w := radial z (y.val x)
  let A := cof (y.grad x)
  ENNReal.ofReal ‖(WithLp.toLp 2 (fun j => w 0 * A 1 j - w 1 * A 0 j) : Space 3)‖

def circleMeasure (y : Field 3) (K : Set (Space 3)) (z : Space 2) (t r : ℝ) :
    Measure (Space 3) :=
  (μH[1] : Measure (Space 3)).restrict (K ∩ {x | cyl z (y.val x) = (t,r)})

def longCircles (y : Field 3) (K : Set (Space 3)) (T : Set ℝ) (c : ℝ) : Prop :=
  ∀ t ∈ T, ∃ p : Space 2, ∀ z : Space 2, ∀ r ∈ Ioo (dist z p) c,
    ENNReal.ofReal c ≤ circleMeasure y K z t r univ

def fiberRegular (y : Field 3) (K : Set (Space 3)) (z : Space 2) (t r : ℝ) : Prop :=
  let μ := circleMeasure y K z t r
  let d := volumeJac y
  let J := circleJac y z
  AEMeasurable d μ ∧ AEMeasurable J μ ∧
    (∀ᵐ x ∂μ, d x ≠ 0 ∧ d x ≠ ∞ ∧ J x ≠ 0 ∧ J x ≠ ∞) ∧
    ((∫⁻ x, d x / J x ∂μ) ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal r)

def slices (y : Field 3) (K : Set (Space 3)) (z : ℕ → Space 2)
    (f : Space 2 → Space 3 → ℝ≥0∞) (i : ℕ) (t r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, f (z i) x ∂circleMeasure y K (z i) t r

theorem stress_section {y : Field 3} {K : Set (Space 3)} {T : Set ℝ}
    (hT : volume T ≠ 0) {c : ℝ} (hc : 0 < c) (hpinch : longCircles y K T c)
    {q s : ℝ} (hq : 2 < q) (hs : 1 / (q - 2) ≤ s)
    {z : ℕ → Space 2} (hd : DenseRange z)
    (hreg : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K (z i) t r)
    (hA : controlled (slices y K z (fun u x => circleJac y u x ^ (q-1))))
    (hB : controlled (slices y K z (fun _ x => volumeJac y x ^ (-(s+1))))) :
    False := by
  have hq' : 0 < q-2 := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  let L := ENNReal.ofReal c ^ (1+(s+1)+(s+1)/(q-1))
  have hl : L ≠ 0 := by unfold L; positivity
  have hl' : L ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  refine pinch_contradiction hd hT hc (by positivity : 0 ≤ s+1)
    (by positivity : 0 ≤ (s+1)/(q-1)) (critical_three hq hs) hl hl'
    (C := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top hA hB
    (long := fun i t r => ENNReal.ofReal c ≤ circleMeasure y K (z i) t r univ) ?_ ?_
  · intro t ht
    obtain ⟨p,hp⟩ := hpinch t ht
    exact ⟨p, fun i => hp (z i)⟩
  · intro i
    filter_upwards [hreg i] with t ht
    filter_upwards [ht] with r hr
    intro hlong
    exact stress_slice _ hr.1 hr.2.1 hr.2.2.1 hs' (by linarith : 1 < q) hlong hr.2.2.2

theorem lipschitz_section {y : Field 3} {K : Set (Space 3)} {T : Set ℝ}
    (hT : volume T ≠ 0) {c : ℝ} (hc : 0 < c) (hpinch : longCircles y K T c)
    {s : ℝ} (hs : 1 ≤ s)
    {z : ℕ → Space 2} (hd : DenseRange z) {M : ℝ≥0∞}
    (hreg : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0), fiberRegular y K (z i) t r)
    (hM : ∀ i, ∀ᵐ t, ∀ᵐ r ∂volume.restrict (Ioi 0),
      ∀ᵐ x ∂circleMeasure y K (z i) t r, circleJac y (z i) x ≤ M)
    (hB : controlled (slices y K z
      (fun u x => M ^ (1+s) * (volumeJac y x ^ (-s) / circleJac y u x)))) :
    False := by
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let L := ENNReal.ofReal c ^ (1+s)
  have hl : L ≠ 0 := by unfold L; positivity
  have hl' : L ≠ ∞ :=
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  refine pinch_contradiction hd hT hc hs'.le (le_refl (0:ℝ)) (by simpa using hs) hl hl'
    (C := ENNReal.ofReal (2 * Real.pi)) ENNReal.ofReal_ne_top hB hB
    (long := fun i t r => ENNReal.ofReal c ≤ circleMeasure y K (z i) t r univ) ?_ ?_
  · intro t ht
    obtain ⟨p,hp⟩ := hpinch t ht
    exact ⟨p, fun i => hp (z i)⟩
  · intro i
    filter_upwards [hreg i, hM i] with t ht hm
    filter_upwards [ht, hm] with r hr hb
    intro hlong
    have h := lipschitz_slice _ hr.1 hr.2.1 hr.2.2.1 hs' hlong hr.2.2.2 hb
    rw [ENNReal.rpow_zero, mul_one]
    exact h.trans (mul_le_mul_left (lintegral_const_mul_le _ _) _)

end Elastic
