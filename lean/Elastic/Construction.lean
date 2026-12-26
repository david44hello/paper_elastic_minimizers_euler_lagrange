-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.DentCap

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ENNReal
namespace Elastic
open DentChart

theorem disc_bound : discsInside (closedBall 0 2) := by
  intro t r h v hv
  have hn := mem_closedBall_zero_iff.mp hv
  have he : ‖horizontal t v‖ ^ 2 = ‖v‖^2+t^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,horizontal,Fin.sum_univ_succ]
    ring
  rw [mem_closedBall_zero_iff]
  have hp := norm_nonneg v
  have ht : t^2 ≤ (1/16:ℝ)^2 := by
    nlinarith [h.1.1,h.1.2]
  nlinarith [h.2.2,norm_nonneg (horizontal t v)]

/-- A ball valid for every gap size. The removed ball in the sphere contains
a fixed neighbourhood of infinity independently of the gap. -/
theorem Model.common_ball {b : ℝ} (M : Model b) :
    ∃ R : ℝ, 0 < R ∧ (∀ x ∉ closedBall 0 R, M.Y x = x) ∧ discsInside (closedBall 0 R) ∧
      MapsTo M.g coreCircle (closedBall 0 R) ∧
      ∀ e c, Shape M.T e c → M.domain (place ∘ c) ⊆ closedBall 0 R := by
  obtain ⟨K,hK,hall⟩ := uniform_target M.T
  obtain ⟨H,hH,hid⟩ := M.fixed_compact
  have hg := isCompact_coreCircle.image_of_continuousOn (M.g_cont.mono core_inside_tube)
  obtain ⟨r,hr⟩ := ((hK.union hH).union hg).isBounded.subset_closedBall 0
  have hu : (K ∪ H) ∪ (M.g '' coreCircle) ⊆ closedBall (0:Space 3) (max r 2) :=
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))
  refine ⟨max r 2,lt_max_of_lt_right (by norm_num),?_,?_,?_,?_⟩
  · exact fun x hx => hid _ fun hh => hx (hu (.inl (.inr hh)))
  · exact fun t s hs v hv => closedBall_subset_closedBall (le_max_right _ _) (disc_bound t s hs v hv)
  · exact fun y hy => hu (.inr (mem_image_of_mem M.g hy))
  · intro e c hc x hx
    by_cases hh : x ∈ H
    · exact hu (.inl (.inr hh))
    · rw [M.domain_eq hc.cap,mem_preimage,hid _ hh] at hx
      exact hu (.inl (.inl (hall _ _ hc hx)))

/-- The domains and boundary data for all small gaps. Both bodies are smooth
images of balls, and the reference map supplies the boundary data. -/
theorem Model.bodies {b : ℝ} (M : Model b) (pal : Published.palais) {e : ℝ}
    (he : e ∈ Ioo (0:ℝ) 1) :
    ∃ c h, Shape M.T e c ∧ body (M.domain (place ∘ c)) h ∧
      ballLike (leftover M.T.D (place ∘ c)) ∧ cuts (leftover M.T.D (place ∘ c)) e ∧
      M.domain (place ∘ c) = M.Y ⁻¹' leftover M.T.D (place ∘ c) ∧
      EqOn M.Y h (frontier (M.domain (place ∘ c))) ∧ InjOn M.Y (M.domain (place ∘ c))ᶜ ∧
      h '' closure (M.domain (place ∘ c)) = closure (leftover M.T.D (place ∘ c)) := by
  obtain ⟨c,hc⟩ := shape_exists M.T he
  obtain ⟨g,hb,heq,himg⟩ := M.boundary_data hc.cap pal
  have hv := (sphereCell.complement pal _ hc.cap.cell hc.cap.inside).1
  exact ⟨c,g,hc,hb,hv,hc.cut pal,M.domain_eq hc.cap,heq,M.injOn.mono (M.exterior_regular hc.cap),himg⟩

/-- The geometric and Sobolev construction of Sections 4 and 5. -/
theorem build_family (pal : Published.palais) : construction := by
  intro p q s hp _ _ hs hs' W hw hg
  obtain ⟨b,M,_,_,hY,_,_,_,ht,hg',hl,_,hE⟩ := reference_map pal hp hs hs'
  obtain ⟨R,hR,hid,hd,hQ,hU⟩ := M.common_ball
  refine ⟨smoothField M.Y,M.g,R,hR,hY,hid,hE _ W q (isCompact_closedBall _ _) hw hg,
    hd,ht,hQ,hg',hl,?_⟩
  intro ε hε
  obtain ⟨e,he,hmin⟩ := exists_between (lt_min hε one_pos)
  obtain ⟨c,h,hc,hb,_,hcut,hpre,htrace,hi,_⟩ := M.bodies pal ⟨he,(lt_min_iff.mp hmin).2⟩
  exact ⟨e,_,_,h,he,(lt_min_iff.mp hmin).1,hb,hU _ _ hc,hcut,hpre,htrace,hi,
    globalField.sobolev_bounded hp hY hb.2.1⟩

end Elastic
