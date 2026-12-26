-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Reference

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
namespace Elastic
open SphereCoords (Pair)
open Trefoil (threeSphere)

/-- A parametrization by the unit circle, smooth with a smooth inverse
on the image. Both functions are given in ambient coordinates. -/
def smoothClosedCurve (C : Set (Space 3)) : Prop :=
  ∃ (γ : ℂ → Space 3) (ψ : Space 3 → ℂ), γ '' sphere 0 1 = C ∧
    LeftInvOn ψ γ (sphere 0 1) ∧ (∀ z ∈ sphere (0 : ℂ) 1, ContDiffAt ℝ ∞ γ z) ∧
    ContDiff ℝ ∞ ψ

namespace Model
variable {b : ℝ} (M : Model b)

/-- The image of the collapsed set in the Euclidean target chart. -/
def curve : Set (Space 3) := {z | (M.T.D.incl z).1 = 0}

theorem Z_preimage : M.Z = M.Y ⁻¹' M.curve := by
  ext x
  change (M.F (M.S.incl x)).1 = 0 ↔ (M.T.D.incl (M.Y x)).1 = 0
  rw [M.incl_Y]

theorem image_on {D : Set (Space 3)} : M.Y '' (M.Y ⁻¹' D) = D :=
  subset_antisymm (image_preimage_subset _ _) fun z hz =>
    ⟨M.g z,show M.Y (M.g z) ∈ D by rwa [M.Y_g],M.Y_g _⟩

theorem curve_image : M.Y '' M.Z = M.curve := by
  rw [M.Z_preimage,M.image_on]

theorem curve_smooth : smoothClosedCurve M.curve := by
  let γ := fun z : ℂ => M.T.D.proj (0,z)
  let ψ := fun x : Space 3 => (M.T.D.incl x).2
  have mem (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : ((0,z) : Pair) ∈ threeSphere := by
    simp [Trefoil.threeSphere,mem_sphere_zero_iff_norm.mp hz]
  have off (z : ℂ) : ((0,z) : Pair) ≠ M.T.D.pole :=
    fun e => M.T.pole_ne (congrArg Prod.fst e.symm)
  have eq (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : M.T.D.incl (γ z) = (0,z) :=
    M.T.D.incl_proj (mem z hz) (off z)
  refine ⟨γ,ψ,?_,fun z hz => congrArg Prod.snd (eq z hz),?_,M.T.D.incl_smooth.snd⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact congrArg Prod.fst (eq z hz)
    · intro hx
      have h0 : (M.T.D.incl x).1 = 0 := hx
      have hn : ‖(M.T.D.incl x).1‖ ^ 2 + ‖(M.T.D.incl x).2‖ ^ 2 = 1 := M.T.D.incl_mem x
      rw [h0,norm_zero] at hn
      have h1 : ‖(M.T.D.incl x).2‖ = 1 := by nlinarith [norm_nonneg (M.T.D.incl x).2]
      refine ⟨_,mem_sphere_zero_iff_norm.mpr h1,?_⟩
      change M.T.D.proj (0,(M.T.D.incl x).2) = x
      rw [← h0,Prod.mk.eta,M.T.D.proj_incl]
  · intro z hz
    exact (M.T.D.proj_smooth (mem z hz) (off z)).comp z
      (f := fun w : ℂ => ((0,w) : Pair)) (contDiffAt_const.prodMk contDiffAt_id)

theorem smooth_complement : smoothIso M.Zᶜ M.Y ∧ M.Y '' M.Zᶜ = M.curveᶜ := by
  refine ⟨smoothIso_of_injOn_open M.Z_closed.isOpen_compl (Subset.refl _) (fun _ hx =>
    M.Y_coordinates hx) M.injOn,?_⟩
  rw [M.Z_preimage,← preimage_compl,M.image_on]

theorem tube_regular : M.Y ⁻¹' tubeRegion ⊆ M.Zᶜ := by
  intro x hx hz
  exact M.T.incl_first hx (by rw [M.incl_Y]; exact hz)

theorem core_preimage : M.Y ⁻¹' coreCircle = M.S.incl ⁻¹' Trefoil.knot := by
  rw [M.knot_eq]
  ext x
  constructor
  · intro hx
    exact ⟨_,hx,M.tube_inv.2 x (core_inside_tube hx)⟩
  · rintro ⟨z,hz,rfl⟩
    rwa [mem_preimage,M.Y_g]

theorem pole_off_knot : M.S.pole ∉ Trefoil.knot := by
  intro h
  have he := (M.E.knot_iff M.J M.S.pole_mem).mpr h
  rw [M.pole,M.T.value] at he
  exact SphereCoords.unit_snd_ne Complex.I_ne_zero he

end Model

/-- Proposition 4.1. The preimage of the core is the trefoil in the source
chart, which misses a point off the knot. The closed tube is carried
diffeomorphically to the standard closed tube with the indicated core.
The non-filling assertion includes both endpoints of both parameter intervals. -/
theorem proposition_4_1 (pal : Published.palais) {p s : ℝ} (hp : 3 < p) (hs : 0 < s)
    (hs' : s < p/(p-2)) :
    ∃ b : ℝ, ∃ M : Model b, ∃ R : ℝ, 0 < R ∧ tubeRegion ⊆ ball 0 R ∧
      IsCompact M.Z ∧ M.Z ⊆ ball 0 R ∧ volume M.Z = 0 ∧
      smoothClosedCurve M.curve ∧ M.curve ⊆ ball 0 R \ tubeRegion ∧
      Continuous M.Y ∧ (∀ x ∉ ball 0 R, M.Y x = x) ∧ M.Y '' M.Z = M.curve ∧
      smoothIso M.Zᶜ M.Y ∧ M.Y '' M.Zᶜ = M.curveᶜ ∧ (∀ x ∈ M.Zᶜ, 0 < (jac M.Y x).det) ∧
      M.S.pole ∉ Trefoil.knot ∧ M.Y ⁻¹' coreCircle = M.S.incl ⁻¹' Trefoil.knot ∧
      smoothIso (M.Y ⁻¹' tubeRegion) M.Y ∧ M.Y '' (M.Y ⁻¹' tubeRegion) = tubeRegion ∧
      tubeInverse M.Y M.g ∧ closedLongitude M.g ∧ globalField p (smoothField M.Y) ∧
      (∫⁻ x in ball 0 R, ENNReal.ofReal (singularDensity p s (jac M.Y x))) < ⊤ := by
  obtain ⟨b,M,hZ,hzero,hY,⟨K,hK,hfix⟩,hi,_,ht,_,_,hen,_⟩ := reference_map pal hp hs hs'
  have hC : IsCompact M.curve := M.curve_image ▸ hZ.image M.continuous
  obtain ⟨r,hr⟩ := ((hK.union tube_compact).union (hZ.union hC)).isBounded.subset_closedBall 0
  let R := max r 0 + 1
  have hR : 0 < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hsub := hr.trans (closedBall_subset_ball
    (show r < R from (le_max_left _ _).trans_lt (lt_add_one _)))
  exact ⟨b,M,R,hR,fun _ h => hsub (.inl (.inr h)),hZ,fun _ h => hsub (.inr (.inl h)),hzero,
    M.curve_smooth,fun _ hx => ⟨hsub (.inr (.inr hx)),fun ht => M.T.incl_first ht hx⟩,
    M.continuous,fun x hx => hfix x fun h => hx (hsub (.inl (.inl h))),M.curve_image,
    M.smooth_complement.1,M.smooth_complement.2,M.orientation pal,M.pole_off_knot,M.core_preimage,
    smoothIso_of_injOn_open M.Z_closed.isOpen_compl M.tube_regular (fun _ hx => M.Y_coordinates hx) hi,
    M.image_on,ht,M.longitude_closed,hY,(lintegral_mono_set ball_subset_closedBall).trans_lt
      (hen _ (isCompact_closedBall 0 R))⟩

end Elastic
