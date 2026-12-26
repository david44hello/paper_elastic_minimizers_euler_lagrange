-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
-- VoronoiFibre.lean - the Voronoi cell deduction in Proposition 4.1, Step 2.
-- version 0.20 - From the punctured torus to the gluing of the hexagon without a disc.
public import Elastic.Definitions
public import Elastic.InsideOut
public import Elastic.HexRadius

/-! Let `Λ` be a nontrivial discrete subgroup of the plane that is invariant under the rotation
`R` through `-π/3`, and let `T_a` be the plane without the open discs of radius `a` around the
points of `Λ`. Let `ψ` be a continuous map from `T_a` onto the fibre `F` that identifies exactly
the points that differ by an element of `Λ`, and that turns `R` into the return map. We show that
the restriction of `ψ` to the Voronoi cell without the disc of radius `a` is a gluing of the
outer edge in the sense of `InsideOut.IsGluing`. The existence of `ψ` is a hypothesis. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
open scoped ContDiff

namespace Elastic
namespace VoronoiFibre

open Complex (I)

variable {Λ : AddSubgroup ℂ} {a ε : ℝ} {v : ℂ}

/-! ### The plane without the lattice discs -/

/-- The plane without the open discs of radius `a` around the points of `Λ`. -/
def latticeComplement (Λ : AddSubgroup ℂ) (a : ℝ) : Set ℂ := {x : ℂ | ∀ l ∈ Λ, a ≤ ‖x - l‖}

theorem sub_mem_latticeComplement {x l : ℂ} (hx : x ∈ latticeComplement Λ a) (hl : l ∈ Λ) :
    x - l ∈ latticeComplement Λ a := fun l' hl' => by
  rw [sub_sub]
  exact hx _ (Λ.add_mem hl hl')

theorem le_norm_of_mem {x : ℂ} (hx : x ∈ latticeComplement Λ a) : a ≤ ‖x‖ := by
  have h := hx 0 Λ.zero_mem
  rwa [sub_zero] at h

/-- The set is invariant under the rotation through `-π/3`. -/
theorem rotate_mem_latticeComplement
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) {x : ℂ}
    (hx : x ∈ latticeComplement Λ a) :
    Complex.exp (-(Real.pi / 3) * I) * x ∈ latticeComplement Λ a := by
  intro l hl
  have h1 : hexRoot * x - l = hexRoot * (x - (l - hexRoot * l)) := by
    linear_combination (-l) * hexRoot_sq
  change a ≤ ‖hexRoot * x - l‖
  rw [h1, norm_mul, norm_hexRoot, one_mul]
  exact hx _ (Λ.sub_mem hl (hR l hl))

/-! ### The Voronoi cell in polar form -/

theorem voronoi_eq_hexagon (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) : voronoi Λ = hexagon v :=
  (hv.voronoi_eq_hexCell hR).trans (hexCell_eq_halfPlanes v)

theorem ray_mem_voronoi_iff (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) (R : ℝ) (h0 : 0 ≤ R) (θ : ℝ) :
    (R : ℂ) * Complex.exp (θ * I) ∈ voronoi Λ ↔ R ≤ hexRadius v θ := by
  rw [voronoi_eq_hexagon hv hR]
  exact ray_mem_hexagon_iff hv.2.1 h0 θ

theorem mem_voronoi_iff (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) (z : ℂ) :
    z ∈ voronoi Λ ↔ ‖z‖ ≤ hexRadius v (Complex.arg z) := by
  have h := ray_mem_voronoi_iff hv hR ‖z‖ (norm_nonneg z) (Complex.arg z)
  rwa [Complex.norm_mul_exp_arg_mul_I] at h

/-- The planar region of `InsideOut` is the Voronoi cell without the open disc of radius `a`. -/
theorem annulus_eq (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) (a : ℝ) :
    InsideOut.annulus (hexRadius v) a = voronoi Λ \ ball 0 a :=
  InsideOut.annulus_eq_sdiff (ray_mem_voronoi_iff hv hR)

/-- Its outer edge is the boundary of the Voronoi cell. -/
theorem outerEdge_eq (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) :
    InsideOut.outerEdge (hexRadius v) = frontier (voronoi Λ) := by
  rw [voronoi_eq_hexagon hv hR]
  exact InsideOut.outerEdge_eq_frontier fun _ h0 θ => ray_mem_frontier_hexagon_iff hv.2.1 h0 θ

/-- A point of the cell outside the disc around `0` lies outside all lattice discs. -/
theorem annulus_subset (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) :
    InsideOut.annulus (hexRadius v) a ⊆ latticeComplement Λ a :=
  fun z hz l hl => hz.1.trans ((mem_voronoi_iff hv hR z).mpr hz.2 l hl)

/-- Every point outside the lattice discs has a representative in the cell without the disc. -/
theorem exists_sub_mem_annulus [DiscreteTopology Λ] (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) {x : ℂ}
    (hx : x ∈ latticeComplement Λ a) :
    ∃ l ∈ Λ, x - l ∈ InsideOut.annulus (hexRadius v) a := by
  obtain ⟨l, hl, h⟩ := exists_sub_mem_voronoi Λ x
  exact ⟨l, hl, hx l hl, (mem_voronoi_iff hv hR _).mp h⟩

/-! ### Equidistant points -/

/-- The equidistance equation defines the perpendicular bisector for
nonzero l and the whole plane for l = 0. -/
theorem norm_eq_sub_iff_re (z l : ℂ) :
    ‖z‖ = ‖z - l‖ ↔ (z * (starRingEnd ℂ) l).re = ‖l‖ ^ 2 / 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  constructor <;> intro h <;> linarith

/-- A point of the cell on the bisecting line of `0` and a nonzero lattice vector lies on the
outer edge: on the ray through this point the bisecting inequality fails behind the point. -/
theorem mem_outerEdge_of_equidistant (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) {z l : ℂ} (hz : z ∈ voronoi Λ)
    (hl : l ∈ Λ) (hl0 : l ≠ 0) (he : ‖z‖ = ‖z - l‖) : z ∈ InsideOut.outerEdge (hexRadius v) := by
  refine le_antisymm ((mem_voronoi_iff hv hR z).mp hz) (not_lt.mp fun hlt => ?_)
  set R := hexRadius v (Complex.arg z)
  set c := (Complex.exp (Complex.arg z * I) * (starRingEnd ℂ) l).re with hc
  have hl2 : 0 < ‖l‖ ^ 2 := pow_pos (norm_pos_iff.mpr hl0) 2
  have h1 : ‖z‖ * c = ‖l‖ ^ 2 / 2 := by
    rw [← (norm_eq_sub_iff_re z l).mp he, hc, ← Complex.re_ofReal_mul, ← mul_assoc,
      Complex.norm_mul_exp_arg_mul_I]
  have h2 : R * c ≤ ‖l‖ ^ 2 / 2 := by
    have h3 := (ray_mem_voronoi_iff hv hR R ((norm_nonneg z).trans hlt.le) (Complex.arg z)).mpr
      le_rfl l hl
    rwa [norm_le_sub_iff_re, mul_assoc, Complex.re_ofReal_mul] at h3
  have h4 : 0 < c := by
    by_contra h5
    have h6 := mul_nonpos_of_nonneg_of_nonpos (norm_nonneg z) (not_lt.mp h5)
    linarith
  have h7 := mul_lt_mul_of_pos_right hlt h4
  linarith

/-- Two different points of the cell that differ by a lattice vector lie on the outer edge. -/
theorem mem_outerEdge_of_sub_mem (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) {z w : ℂ} (hz : z ∈ voronoi Λ)
    (hw : w ∈ voronoi Λ) (hsub : z - w ∈ Λ) (hne : z ≠ w) :
    z ∈ InsideOut.outerEdge (hexRadius v) ∧ w ∈ InsideOut.outerEdge (hexRadius v) := by
  obtain ⟨-, h1, h2⟩ := hv.voronoi_glue hR hz hw hsub hne
  have h0 : z - w ≠ 0 := sub_ne_zero.mpr hne
  exact ⟨mem_outerEdge_of_equidistant hv hR hz hsub h0 h1,
    mem_outerEdge_of_equidistant hv hR hw (Λ.neg_mem hsub) (neg_ne_zero.mpr h0) h2⟩

/-! ### The gluing -/

/-- `ψ` induces an equivariant identification of the torus `ℂ/Λ` without the open disc of radius
`a` around `0` with the fibre. -/
structure IsTorusMap (Λ : AddSubgroup ℂ) (a ε : ℝ)
    (ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)) : Prop where
  continuous : Continuous ψ
  surjective : Function.Surjective ψ
  eq_iff : ∀ x y : latticeComplement Λ a, ψ x = ψ y ↔ (x : ℂ) - y ∈ Λ
  map_rotate : ∀ x y : latticeComplement Λ a, (y : ℂ) = Complex.exp (-(Real.pi / 3) * I) * x →
    (ψ y : ℂ × ℂ) = Trefoil.monodromy (ψ x)

/-- The restriction of `ψ` to the Voronoi cell without the disc of radius `a`. -/
def cellMap (hv : IsShortest Λ v) (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ)
    (ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)) :
    InsideOut.annulus (hexRadius v) a → Trefoil.fibre (Ici ε) :=
  fun z => ψ ⟨z, annulus_subset hv hR z.2⟩

/-- For every shortest vector the restriction of `ψ` to the cell is a gluing of the outer edge. -/
theorem isGluing_cellMap [DiscreteTopology Λ] (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ)
    {ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)} (hψ : IsTorusMap Λ a ε ψ) :
    InsideOut.IsGluing (hexRadius v) a ε (cellMap hv hR ψ) where
  continuous := hψ.continuous.comp (continuous_subtypeVal.subtype_mk _)
  surjective y := by
    obtain ⟨x, rfl⟩ := hψ.surjective y
    obtain ⟨l, hl, h⟩ := exists_sub_mem_annulus hv hR x.2
    refine ⟨⟨x - l, h⟩, (hψ.eq_iff _ _).mpr ?_⟩
    change (x : ℂ) - l - x ∈ Λ
    rw [sub_sub_cancel_left]
    exact Λ.neg_mem hl
  map_rotate z w h := hψ.map_rotate _ _ h
  eq_or_edge z w h := by
    have hsub : (z : ℂ) - w ∈ Λ := (hψ.eq_iff _ _).mp h
    rcases eq_or_ne (z : ℂ) w with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (mem_outerEdge_of_sub_mem hv hR ((mem_voronoi_iff hv hR _).mpr z.2.2)
        ((mem_voronoi_iff hv hR _).mpr w.2.2) hsub h1)

/-- Two points of the cell are glued exactly if they differ by a lattice vector. -/
theorem cellMap_eq_iff (hv : IsShortest Λ v)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ)
    {ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)} (hψ : IsTorusMap Λ a ε ψ)
    (z w : InsideOut.annulus (hexRadius v) a) :
    cellMap hv hR ψ z = cellMap hv hR ψ w ↔ (z : ℂ) - w ∈ Λ :=
  hψ.eq_iff _ _

/-- Proposition 4.1, Step 2, the Voronoi cell: if the torus `ℂ/Λ` without a disc is identified
with the fibre equivariantly, then the fibre arises from the hexagon of a shortest vector without
this disc by a gluing of the outer edge. The gluing is the restriction of the identification. -/
theorem exists_isGluing (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ)
    {ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)} (hc : Continuous ψ)
    (hs : Function.Surjective ψ)
    (hiff : ∀ x y : latticeComplement Λ a, ψ x = ψ y ↔ (x : ℂ) - y ∈ Λ)
    (hrot : ∀ x y : latticeComplement Λ a, (y : ℂ) = Complex.exp (-(Real.pi / 3) * I) * x →
      (ψ y : ℂ × ℂ) = Trefoil.monodromy (ψ x)) :
    ∃ v ∈ Λ, v ≠ 0 ∧ (∀ z ∈ Λ, z ≠ 0 → ‖v‖ ≤ ‖z‖) ∧
      ∃ q : InsideOut.annulus (hexRadius v) a → Trefoil.fibre (Ici ε),
        InsideOut.IsGluing (hexRadius v) a ε q ∧
        ∀ (z : InsideOut.annulus (hexRadius v) a) (x : latticeComplement Λ a),
          (x : ℂ) = z → q z = ψ x := by
  obtain ⟨v, hv⟩ := exists_isShortest Λ hΛ
  refine ⟨v, hv.1, hv.2.1, hv.2.2, cellMap hv hR ψ,
    isGluing_cellMap hv hR ⟨hc, hs, hiff, hrot⟩, fun z x h => ?_⟩
  exact congrArg ψ (Subtype.ext h.symm)

/-! ### The map on the exterior of the tube -/

/-- The identity is an admissible radial scale. -/
theorem isRadialScale_id {R : ℝ} : InsideOut.IsRadialScale (fun ρ => ρ) R :=
  ⟨continuousOn_id, strictMono_id.strictMonoOn _, rfl, rfl⟩

/-- The function `k` of the paper is an admissible radial scale. Only its continuity, its
strict increase and the values `k(0) = 0` and `k(ρ) = ρ` for `ρ ≥ 1/2` are used. -/
theorem isRadialScale_of_eq_id {k : ℝ → ℝ} {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 2)
    (hc : ContinuousOn k (Icc 0 1)) (hm : StrictMonoOn k (Icc 0 1)) (h0 : k 0 = 0)
    (h1 : ∀ ρ, 1 / 2 ≤ ρ → ρ ≤ 1 → k ρ = ρ) : InsideOut.IsRadialScale k (1 - η) := by
  have hsub : Icc (0 : ℝ) (1 - η) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  exact ⟨hc.mono hsub, hm.mono hsub, h0, h1 _ (by linarith) (by linarith)⟩

/-- Proposition 4.1, Step 2, on the exterior of the tube. Let the radius `a` of the removed disc
be less than a quarter of the length of the nonzero lattice vectors, and put `m = ‖v‖/2` and
`a = ηm` for a shortest vector `v`. Then `0 < η < 1/2`, and the identification `ψ` of the torus
without the disc with the fibre gives the hypotheses of `InsideOut.exists_exterior_map` for every
radial scale `k` on `[0, 1 - η]`. -/
theorem exists_exterior_map (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * I) * z ∈ Λ) (ha : 0 < a)
    (hsmall : ∀ l ∈ Λ, l ≠ 0 → a < ‖l‖ / 4) (hε : 0 < ε)
    {ψ : latticeComplement Λ a → Trefoil.fibre (Ici ε)} (hψ : IsTorusMap Λ a ε ψ) :
    ∃ v ∈ Λ, v ≠ 0 ∧ (∀ z ∈ Λ, z ≠ 0 → ‖v‖ ≤ ‖z‖) ∧
      ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ η * (‖v‖ / 2) = a ∧
      ∃ (q : InsideOut.annulus (hexRadius v) (η * (‖v‖ / 2)) → Trefoil.fibre (Ici ε))
        (hq : InsideOut.IsGluing (hexRadius v) (η * (‖v‖ / 2)) ε q),
        (∀ (z : InsideOut.annulus (hexRadius v) (η * (‖v‖ / 2))) (x : latticeComplement Λ a),
          (x : ℂ) = z → q z = ψ x) ∧
        ∀ k : ℝ → ℝ, InsideOut.IsRadialScale k (1 - η) →
          ∃ r : ℝ → ℝ → ℝ, InsideOut.IsProfile r (hexRadius v) (‖v‖ / 2) ∧
            (∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 ≤ x.1}) ∧
            ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => r x.1 x.2) {x | 0 < x.1} ∧
            Trefoil.IsFibreMap (1 - η) (InsideOut.fibreMap hq r η k) ∧
            ∃ (Y : C(Trefoil.region (Ici ε), closedBall (0 : ℂ) (1 - η) × Circle))
              (Z : Set (Trefoil.region (Ici ε))),
              Z = Trefoil.torusMap (Ici ε) ''
                {p | p.1 ∈ q '' {z | (z : ℂ) ∈ InsideOut.outerEdge (hexRadius v)}} ∧
              (∀ ρ θ t : ℝ, ∀ z : InsideOut.annulus (hexRadius v) (η * (‖v‖ / 2)),
                ρ ∈ Icc 0 (1 - η) → InsideOut.polarMap r (ρ, θ) = z →
                ((Y (Trefoil.cover (Ici ε) (q z, t))).1 : ℂ) =
                    Complex.exp ((t / 6 : ℝ) * I) * (k ρ * Complex.exp ((-θ : ℝ) * I)) ∧
                  (Y (Trefoil.cover (Ici ε) (q z, t))).2 = Circle.exp t) ∧
              Function.Surjective Y ∧
              Y '' Z = Trefoil.core (1 - η) ∧
              Y ⁻¹' Trefoil.core (1 - η) = Z ∧
              ∃ e : (Zᶜ : Set (Trefoil.region (Ici ε))) ≃ₜ
                  ((Trefoil.core (1 - η))ᶜ : Set (closedBall (0 : ℂ) (1 - η) × Circle)),
                ∀ x, (e x : closedBall (0 : ℂ) (1 - η) × Circle) = Y x := by
  obtain ⟨v, hv⟩ := exists_isShortest Λ hΛ
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv.2.1
  have hav := hsmall v hv.1 hv.2.1
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η * (‖v‖ / 2) = a := ⟨a / (‖v‖ / 2), div_mul_cancel₀ a (by positivity)⟩
  subst hη
  have hη0 : 0 < η := pos_of_mul_pos_left ha (by positivity)
  have hη2 : η < 1 / 2 := by
    by_contra h
    have h1 := mul_le_mul_of_nonneg_right (not_lt.mp h) (half_pos hn).le
    linarith
  have hq := isGluing_cellMap hv hR hψ
  refine ⟨v, hv.1, hv.2.1, hv.2.2, η, hη0, hη2, rfl, cellMap hv hR ψ, hq,
    fun z x h => congrArg ψ (Subtype.ext h.symm), fun k hk => ?_⟩
  obtain ⟨r, h1, h2, h3, h4, Y, Z, h5, h6, h7, -, h9, h10⟩ :=
    InsideOut.exists_exterior_map (lipschitzWith_hexRadius hv.2.1) (half_pos hn)
      (half_norm_le_hexRadius hv.2.1) (hexRadius_periodic v) hη0 hη2 hk hε hq
  refine ⟨r, h1, h2, h3, h4, Y, Z, h5, h6, h7, ?_, h9, h10⟩
  rw [← h9, image_preimage_eq _ h7]

end VoronoiFibre
end Elastic
