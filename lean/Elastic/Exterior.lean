-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.RoundCut

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff NNReal
namespace Elastic
open InsideOut Equianharmonic Trefoil
open Complex (I)

/-- The data for the exterior map, retaining the smoothness of the coordinates
and the exact power law at the singular set. -/
structure Exterior (b : ℝ) where
  A : FlatChart
  η : ℝ
  cut : A.Cut η
  r : ℝ → ℝ → ℝ
  profile : IsProfile r (hexRadius A.v) A.inner
  lip : ∃ L : ℝ≥0, LipschitzOnWith L (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}
  smooth : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1}
  k : ℝ → ℝ
  radial : IsRadialScale k (1 - η)
  deriv_pos : ∀ x, 0 < x → ContDiffAt ℝ ∞ k x ∧ 0 < deriv k x
  near_one : ∀ x, 1/2 ≤ x → k x = x
  near_zero : ∃ u, 0 < u ∧ u < 1/2 ∧ u^b < 1/2 ∧ ∀ x ∈ Icc 0 u, k x = x^b

namespace Exterior

variable {b : ℝ}

theorem of_chart (A : FlatChart) (hb : 0 < b) (hb' : b < 1) : Nonempty (Exterior b) := by
  obtain ⟨η,hη⟩ := A.exists_cut
  obtain ⟨k,_,_,_,_,h₁,h₂,h₃,h₄⟩ := exists_radialScale hb hb'
  obtain ⟨r,hr,hL,hS⟩ := exists_isProfile (lipschitzWith_hexRadius A.shortest.2.1)
    A.inner_pos A.inradius (hexRadius_periodic A.v)
  exact ⟨⟨A,η,hη,r,hr,hL,hS,k,h₄ η hη.pos (by linarith [hη.small]),h₁,h₂,h₃⟩⟩

variable (E : Exterior b)

def ε := E.A.threshold E.η
def R := 1-E.η

theorem pos : 0 < E.ε := E.A.threshold_pos E.cut.pos
theorem small : E.η < 1/2 := by linarith [E.cut.small]
theorem R_pos : 0 < E.R := by unfold R; linarith [E.small]
theorem collar_size : E.A.threshold (2*E.η) < tubeRadius := E.cut.tube

theorem ε_lt : E.ε < E.A.threshold (2*E.η) :=
  pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (show E.η < 2*E.η by linarith [E.cut.pos])
    E.A.width_pos) (mul_pos E.cut.pos E.A.width_pos).le (by decide)

theorem tube_size : E.ε < tubeRadius := E.ε_lt.trans E.collar_size

def Φ : fibre (Ici E.ε) → ℂ := fibreMap E.cut.isGluing E.r E.η E.k

theorem isFibreMap : IsFibreMap E.R E.Φ :=
  E.profile.isFibreMap E.cut.pos E.small E.radial E.cut.isGluing

def Y : C(region (Ici E.ε), closedBall (0:ℂ) E.R × Circle) := E.isFibreMap.descent

theorem Y_surj : Function.Surjective E.Y := E.isFibreMap.descent_surjective

def Z := sweep E.Φ

theorem Y_core : E.Y ⁻¹' core E.R = E.Z := E.isFibreMap.preimage_core

theorem Y_image : E.Y '' E.Z = core E.R := E.isFibreMap.image_sweep

def offCore : (E.Zᶜ : Set (region (Ici E.ε))) ≃ₜ
    ((core E.R)ᶜ : Set (closedBall (0:ℂ) E.R × Circle)) :=
  letI := compactSpace_region_Ici E.pos
  E.isFibreMap.offCore

theorem offCore_eq (x : (E.Zᶜ : Set (region (Ici E.ε)))) :
    (E.offCore x : closedBall (0:ℂ) E.R × Circle) = E.Y x :=
  rfl

/-- The sector chart in the source is made from the map of the plane to
the fibre, followed by the flow. -/
def source (ρ θ t : ℝ) := flow t (E.A.point (polarMap E.r (ρ,θ)))

theorem source_mem {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) (θ t : ℝ) :
    E.source ρ θ t ∈ region (Ici E.ε) := by
  have hz := E.profile.polarMap_mem E.cut.pos E.small hρ θ
  exact (flow_mem_angular (E.cut.q ⟨_,hz⟩).2 t).1

theorem Y_source {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) (θ t : ℝ) :
    ((E.Y ⟨_, E.source_mem hρ θ t⟩).1 : ℂ) =
      Complex.exp ((t/6:ℝ)*I) * (E.k ρ * Complex.exp ((-θ:ℝ)*I)) ∧
    (E.Y ⟨_, E.source_mem hρ θ t⟩).2 = Circle.exp t := by
  let z := (⟨_, E.profile.polarMap_mem E.cut.pos E.small hρ θ⟩ :
    annulus (hexRadius E.A.v) (E.η*E.A.inner))
  have he : E.Φ (E.cut.q z) = E.k ρ * Complex.exp ((-θ:ℝ)*I) :=
    (E.profile.fibreMap_apply E.cut.pos E.small E.radial E.cut.isGluing z).trans
      (E.profile.insideOut_polarMap E.cut.pos hρ θ)
  rw [← he]
  exact E.isFibreMap.descent_flow (E.cut.q z) t

theorem exists_source (x : region (Ici E.ε)) :
    ∃ ρ ∈ Icc 0 E.R, ∃ θ ∈ Icc 0 (2*Real.pi), ∃ t ∈ Icc 0 (2*Real.pi),
      E.source ρ θ t = x := by
  obtain ⟨⟨y,t⟩,he⟩ := torusMap_surjective _ x
  obtain ⟨z,rfl⟩ := E.cut.isGluing.surjective y
  obtain ⟨⟨ρ,θ⟩,⟨hρ,hθ⟩,hz⟩ := E.profile.exists_polarMap_eq E.small z.2
  refine ⟨ρ,hρ,θ,hθ,2*Real.pi*t,⟨mul_nonneg (by positivity) t.2.1,?_⟩,?_⟩
  · exact mul_le_of_le_one_right (by positivity) t.2.2
  · unfold source
    rw [hz]
    exact congrArg Subtype.val he

end Exterior
end Elastic
