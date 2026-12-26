-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.NoGap
public import Elastic.Meridian
public import Elastic.BoundaryNoGap

@[expose] public section
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius
namespace Elastic

/-- Remark 7.1. Removing the whole tube gives stress outside local L¹ for
every admissible competitor. A meridian obstructs a homeomorphism to a ball.
The prescribed boundary values also obstruct a homeomorphism to the closed target. -/
theorem remark_stress (degree : Published.degreeSpace) (coarea : Published.coareaSpace)
    (pal : Published.palais) {p q s : ℝ} (hp : 3 < p) (hq : 2 < q)
    (hs : 1/(q-2) ≤ s) (hs' : s < p/(p-2))
    {W : Density 3} (hw : W1 W) (hg : W2 W p q s) (hder : W3 W s) :
    ∃ b : ℝ, ∃ M : Model b, ∃ R : ℝ, 0 < R ∧ tubeRegion ⊆ ball 0 R ∧
      (∀ x ∉ ball 0 R, M.Y x = x) ∧
      let U := ball 0 R \ M.Y ⁻¹' tubeRegion
      IsOpen U ∧ Bornology.IsBounded U ∧ admissible U M.Y W (smoothField M.Y) ∧
      (∀ y, admissible U M.Y W y → ¬ locallyL1 U (fun x => stress W (y.grad x))) ∧
      (¬ Nonempty (U ≃ₜ ball (0 : Space 3) 1)) ∧
      ¬ ∃ φ : closure U ≃ₜ closure (ball 0 R \ tubeRegion),
        ∀ x : closure U, (x : Space 3) ∈ frontier U → (φ x : Space 3) = M.Y x := by
  have hs₀ : 0 < s := (one_div_pos.mpr (sub_pos.mpr hq)).trans_le hs
  obtain ⟨b,M,hZ,_,hF,⟨K,hK,hfix⟩,hinj,_,ht,hgc,hloop,_,hen⟩ :=
    reference_map pal hp hs₀ hs'
  have hk := ((hK.union tube_compact).union (hZ.image M.continuous)).union
    (isCompact_coreCircle.image_of_continuousOn (M.g_cont.mono core_inside_tube))
  have hm := isCompact_range (M.continuous.comp M.meridian_cont)
  obtain ⟨r,hr⟩ := (hk.union hm).isBounded.subset_closedBall 0
  let R := max r 3 + 1
  have hR : 3 < R := (le_max_right _ _).trans_lt (lt_add_one _)
  have hlarge := hr.trans (closedBall_subset_ball
    (show r < R from (le_max_left _ _).trans_lt (lt_add_one _)))
  obtain ⟨hsub, hmer⟩ := union_subset_iff.mp hlarge
  have hT : tubeRegion ⊆ ball (0:Space 3) R := fun _ hx => hsub (.inl (.inl (.inr hx)))
  have hfixed : ∀ x ∉ ball (0:Space 3) R, M.Y x = x :=
    fun x hx => hfix _ fun h => hx (hsub (.inl (.inl (.inl h))))
  let V := ball (0:Space 3) R \ tubeRegion
  let U := M.Y ⁻¹' V
  have hi : InjOn M.Y Uᶜ := by
    apply hinj.mono
    intro x hx hz
    apply hx
    have hn : M.Y x ∉ tubeRegion := by
      intro hm
      apply M.T.incl_first hm
      rw [M.incl_Y]
      exact hz
    exact ⟨hsub (.inl (.inr (mem_image_of_mem _ hz))),hn⟩
  have heq : U = ball 0 R \ M.Y ⁻¹' tubeRegion := no_gap_body hfixed hi
  have hU : U ⊆ closedBall 0 R := by rw [heq]; exact sdiff_subset.trans ball_subset_closedBall
  have hb := (isBounded_closedBall (x := (0:Space 3)) (r := R)).subset hU
  have ho : IsOpen U := (isOpen_ball.sdiff tube_compact.isClosed).preimage M.continuous
  have hd : discsInside (closedBall 0 R) :=
    fun _ _ h _ hx => closedBall_subset_closedBall (by linarith : 2 ≤ R) (disc_bound _ _ h _ hx)
  have hgQ : MapsTo M.g coreCircle (closedBall 0 R) :=
    fun _ hx => ball_subset_closedBall (hsub (.inr (mem_image_of_mem _ hx)))
  have he : energy U W (smoothField M.Y) < ∞ :=
    (lintegral_mono_set hU).trans_lt (hen _ W q (isCompact_closedBall _ _) hw hg)
  refine ⟨b,M,R,by linarith,hT,hfixed,?_⟩
  dsimp only
  rw [← heq]
  refine ⟨ho,hb,⟨M.continuous.continuousOn,fun _ _ => rfl,
    globalField.sobolev_bounded hp hF hb,he⟩,?_,M.no_ball (fun w => hmer ⟨w,rfl⟩),?_⟩
  · exact no_gap_stress degree coarea hp hq hs hw hg hder hF
      (fun x hx => hfixed x (fun h => hx (ball_subset_closedBall h))) hd ht hgc hgQ hloop rfl hi
  · exact (no_gap_boundary_values degree hp hF
      (fun x hx => hfixed x (fun h => hx (ball_subset_closedBall h))) ht hgc hloop hR
      (U := U) (V := V) rfl rfl).1

end Elastic
