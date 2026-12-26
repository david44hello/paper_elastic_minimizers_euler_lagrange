-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Coordinates
public import Elastic.ChartEnergy

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology ContDiff Matrix.Norms.Frobenius
namespace Elastic

/-- When the map and a local left inverse are smooth at the corresponding points,
the Jacobian does not vanish. -/
theorem CoordinatesAt.det_jac_ne_zero {f : Space 3 → Space 3} {x : Space 3}
    (hf : CoordinatesAt f x) : (jac f x).det ≠ 0 := by
  obtain ⟨D,hD⟩ := hf.equiv rfl
  rw [chart_det_jac,hD.fderiv]
  exact (LinearEquiv.isUnit_det' D.toLinearEquiv).ne_zero

/-- The Jacobian is continuous at every point of smoothness. -/
theorem continuousAt_det_jac {f : Space 3 → Space 3} {x : Space 3}
    (hf : ContDiffAt ℝ ∞ f x) : ContinuousAt (fun y => (jac f y).det) x := by
  have h : ContinuousAt (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt
  simp only [chart_det_jac]
  exact ContinuousLinearMap.continuous_det.continuousAt.comp h

/-- On a connected set of regular points the Jacobian keeps its sign. -/
theorem det_jac_pos_of_exists {f : Space 3 → Space 3} {Ω : Set (Space 3)}
    (hc : IsPreconnected Ω) (hf : ∀ x ∈ Ω, CoordinatesAt f x)
    (h : ∃ x ∈ Ω, 0 < (jac f x).det) : ∀ x ∈ Ω, 0 < (jac f x).det := by
  obtain ⟨a,ha,hpos⟩ := h
  intro x hx
  by_contra hn
  have hcont : ContinuousOn (fun y => (jac f y).det) Ω := fun y hy =>
    (continuousAt_det_jac (hf y hy).1).continuousWithinAt
  obtain ⟨y,hy,hy'⟩ := hc.intermediate_value hx ha hcont ⟨not_lt.mp hn,hpos.le⟩
  exact (hf y hy).det_jac_ne_zero hy'

theorem det_jac_of_eventuallyEq_id {f : Space 3 → Space 3} {x : Space 3}
    (h : f =ᶠ[𝓝 x] id) : (jac f x).det = 1 := by
  rw [chart_det_jac,h.fderiv_eq,fderiv_id]
  exact LinearMap.det_id

/-- A smooth map with smooth local left inverses on a connected open set preserves orientation
if it is the identity near one point. -/
theorem det_jac_pos_of_eventuallyEq_id {f : Space 3 → Space 3} {Ω : Set (Space 3)}
    (_ : IsOpen Ω) (hc : IsPreconnected Ω) (hf : ∀ x ∈ Ω, CoordinatesAt f x)
    (h : ∃ x ∈ Ω, f =ᶠ[𝓝 x] id) : ∀ x ∈ Ω, 0 < (jac f x).det := by
  obtain ⟨a,ha,he⟩ := h
  exact det_jac_pos_of_exists hc hf ⟨a,ha,by rw [det_jac_of_eventuallyEq_id he]; exact one_pos⟩

/-- A map that is the identity off a compact set is the identity near some point off this set. -/
theorem exists_eventuallyEq_id {g : Space 3 → Space 3} {K : Set (Space 3)}
    (hK : IsCompact K) (h : ∀ x ∉ K, g x = x) : ∃ x ∉ K, g =ᶠ[𝓝 x] id := by
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem K).mp hK.ne_univ
  exact ⟨x,hx,(hK.isClosed.isOpen_compl.eventually_mem hx).mono h⟩

/-- A smooth map of the whole space with a smooth left inverse preserves orientation if
it is the identity off a compact set. -/
theorem det_jac_pos_of_compact {g l : Space 3 → Space 3} (hg : ContDiff ℝ ∞ g)
    (hl : ContDiff ℝ ∞ l) (hinv : Function.LeftInverse l g)
    (h : ∃ K, IsCompact K ∧ ∀ x ∉ K, g x = x) : ∀ x, 0 < (jac g x).det := by
  obtain ⟨K,hK,hid⟩ := h
  obtain ⟨a,-,ha⟩ := exists_eventuallyEq_id hK hid
  exact fun x => det_jac_pos_of_eventuallyEq_id isOpen_univ isPreconnected_univ
    (fun y _ => ⟨hg.contDiffAt,l,hl.contDiffAt,Eventually.of_forall hinv⟩)
    ⟨a,mem_univ a,ha⟩ x (mem_univ x)

/-- A smooth map with a smooth global left inverse is a smooth isomorphism on every set. -/
theorem smoothIso_of_leftInverse {g l : Space 3 → Space 3} (hg : ContDiff ℝ ∞ g)
    (hl : ContDiff ℝ ∞ l) (hinv : Function.LeftInverse l g) (D : Set (Space 3)) :
    smoothIso D g :=
  ⟨l,fun x _ => hinv x,⟨univ,isOpen_univ,subset_univ _,hg.contDiffOn⟩,
    ⟨univ,isOpen_univ,subset_univ _,hl.contDiffOn⟩⟩

/-- The image of an open set of regular points is open. -/
theorem isOpen_image_of_coordinates {f : Space 3 → Space 3} {V : Set (Space 3)}
    (hV : IsOpen V) (hf : ∀ x ∈ V, CoordinatesAt f x) : IsOpen (f '' V) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨D,hD⟩ := (hf x hx).equiv rfl
  have hs : HasStrictFDerivAt f (D : Space 3 →L[ℝ] Space 3) x :=
    (hf x hx).1.hasStrictFDerivAt hD (by simp)
  rw [← hs.map_nhds_eq_of_equiv]
  exact image_mem_map (hV.mem_nhds hx)

/-- A map which is injective on an open set of regular points is a smooth isomorphism
on every subset. -/
theorem smoothIso_of_injOn_open {f : Space 3 → Space 3} {D V : Set (Space 3)}
    (hV : IsOpen V) (hD : D ⊆ V) (hf : ∀ x ∈ V, CoordinatesAt f x) (hinj : InjOn f V) :
    smoothIso D f := by
  have hl : LeftInvOn (Function.invFunOn f V) f V := hinj.leftInvOn_invFunOn
  refine ⟨Function.invFunOn f V,hl.mono hD,
    ⟨V,hV,hD,fun x hx => (hf x hx).1.contDiffWithinAt⟩,
    ⟨f '' V,isOpen_image_of_coordinates hV hf,image_mono hD,?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  have hid : CoordinatesAt (id : Space 3 → Space 3) x :=
    ⟨contDiffAt_id,id,contDiffAt_id,Eventually.of_forall fun _ => rfl⟩
  exact ((hf x hx).transition hid rfl
    ((hV.eventually_mem hx).mono fun y hy => hl hy)).1.contDiffWithinAt

/-- For a smooth map, injectivity on a compact set and the local coordinate
property near it give a smooth isomorphism. The proof constructs the inverse. -/
theorem smoothIso_of_isCompact {f : Space 3 → Space 3} {D : Set (Space 3)}
    (hD : IsCompact D) (hinj : InjOn f D) (hf : ∀ᶠ x in 𝓝ˢ D, CoordinatesAt f x) :
    smoothIso D f := by
  have hloc : ∀ x ∈ D, ∃ u ∈ 𝓝 x, InjOn f u := by
    intro x hx
    obtain ⟨-,φ,-,hφ⟩ := hf.self_of_nhdsSet x hx
    exact ⟨_,hφ,fun y hy z hz he => by
      rw [← show φ (f y) = y from hy,he]; exact hz⟩
  obtain ⟨T,hT,hTinj⟩ := hinj.exists_mem_nhdsSet hD
    (fun x hx => (hf.self_of_nhdsSet x hx).1.continuousAt) hloc
  obtain ⟨V,hV,hDV,hVT⟩ := mem_nhdsSet_iff_exists.mp (inter_mem hT hf)
  exact smoothIso_of_injOn_open hV hDV (fun x hx => (hVT hx).2)
    (hTinj.mono fun x hx => (hVT hx).1)

theorem smoothIso_closedBall {f : Space 3 → Space 3}
    (hinj : InjOn f (closedBall 0 1))
    (hf : ∀ᶠ x in 𝓝ˢ (closedBall (0 : Space 3) 1), CoordinatesAt f x) :
    smoothIso (closedBall 0 1) f :=
  smoothIso_of_isCompact (isCompact_closedBall 0 1) hinj hf

end Elastic
