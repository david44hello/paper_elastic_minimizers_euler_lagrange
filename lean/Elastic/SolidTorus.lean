-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.Trefoil

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius

namespace Elastic
namespace Trefoil

open Complex (I)

/-! ### Fibre maps onto a disc

A map `Φ` from the fibre onto the closed disc of radius `R` that turns the return map into the
rotation through `π/3` descends to a map from `region J` onto the solid torus
`closedBall 0 R × Circle`. On the point `flow (2πs) y` it is
`(e^{iπs/3} Φ(y), e^{2πis})`. -/

/-- The properties of the fibre map: it is continuous, its image is the closed disc of radius
`R`, it turns the return map into the rotation through `π/3`, and it is injective outside the
preimage of the centre. -/
structure IsFibreMap {J : Set ℝ} (R : ℝ) (Φ : fibre J → ℂ) : Prop where
  continuous : Continuous Φ
  range_eq : range Φ = closedBall 0 R
  map_monodromy : ∀ y : fibre J, Φ ⟨monodromy y, monodromy_mem_fibre.mpr y.2⟩ =
    Complex.exp ((Real.pi / 3 : ℝ) * I) * Φ y
  injOn : InjOn Φ {y | Φ y ≠ 0}

/-- The core circle `{0} × Circle` of the solid torus. -/
def core (R : ℝ) : Set (closedBall (0 : ℂ) R × Circle) := {p | (p.1 : ℂ) = 0}

/-- The sweep of the zero fibre: all points `flow (2πs) y` with `Φ(y) = 0`. -/
def sweep {J : Set ℝ} (Φ : fibre J → ℂ) : Set (region J) :=
  torusMap J '' {q | Φ q.1 = 0}

theorem norm_exp_mul (t : ℝ) (z : ℂ) : ‖Complex.exp (t * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

namespace IsFibreMap

variable {J : Set ℝ} {R : ℝ} {Φ : fibre J → ℂ}

theorem mem_closedBall (h : IsFibreMap R Φ) (y : fibre J) : Φ y ∈ closedBall (0 : ℂ) R :=
  h.range_eq ▸ mem_range_self y

theorem rotate_mem (h : IsFibreMap R Φ) (y : fibre J) (t : ℝ) :
    Complex.exp (t * I) * Φ y ∈ closedBall (0 : ℂ) R := by
  have h1 := h.mem_closedBall y
  rw [mem_closedBall_zero_iff] at h1 ⊢
  rwa [norm_exp_mul]

/-- The map `(y,s) ↦ (e^{iπs/3} Φ(y), e^{2πis})` on fibre times `[0,1]`. -/
def twist (h : IsFibreMap R Φ) : C(fibre J × unitInterval, closedBall (0 : ℂ) R × Circle) where
  toFun q := (⟨Complex.exp ((Real.pi * q.2 / 3 : ℝ) * I) * Φ q.1, h.rotate_mem q.1 _⟩,
    Circle.exp (2 * Real.pi * q.2))
  continuous_toFun := by
    have hc := h.continuous
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_ <;> fun_prop

/-- The values at the glued end points agree. -/
theorem twist_glue (h : IsFibreMap R Φ) {p q : fibre J × unitInterval} (hg : glue J p q) :
    h.twist p = h.twist q := by
  obtain ⟨h1, h2, h3⟩ := hg
  have h4 : q.1 = ⟨monodromy p.1, monodromy_mem_fibre.mpr p.1.2⟩ := Subtype.ext h3
  refine Prod.ext (Subtype.ext ?_) ?_
  · change Complex.exp ((Real.pi * p.2 / 3 : ℝ) * I) * Φ p.1 =
      Complex.exp ((Real.pi * q.2 / 3 : ℝ) * I) * Φ q.1
    rw [h1, h2, h4, h.map_monodromy]
    simp
  · change Circle.exp (2 * Real.pi * p.2) = Circle.exp (2 * Real.pi * q.2)
    rw [h1, h2]
    simp

/-- The induced map from `region J` to the solid torus. -/
def descent (h : IsFibreMap R Φ) : C(region J, closedBall (0 : ℂ) R × Circle) where
  toFun x := Quot.lift h.twist (fun _ _ hg => h.twist_glue hg) ((mappingTorusHomeo J).symm x)
  continuous_toFun :=
    (continuous_quot_lift _ h.twist.continuous).comp (mappingTorusHomeo J).symm.continuous

/-- The induced map on the mapping torus. -/
theorem descent_mappingTorusHomeo (h : IsFibreMap R Φ) (q : fibre J × unitInterval) :
    h.descent (mappingTorusHomeo J (Quot.mk _ q)) = h.twist q := by
  change Quot.lift h.twist _ ((mappingTorusHomeo J).symm (mappingTorusHomeo J _)) = _
  rw [Homeomorph.symm_apply_apply]

theorem descent_torusMap (h : IsFibreMap R Φ) (q : fibre J × unitInterval) :
    h.descent (torusMap J q) = h.twist q :=
  h.descent_mappingTorusHomeo q

/-- The induced map on representatives. -/
theorem descent_mk (h : IsFibreMap R Φ) (y : fibre J) (s : unitInterval) :
    ((h.descent (torusMap J (y, s))).1 : ℂ) = Complex.exp ((Real.pi * s / 3 : ℝ) * I) * Φ y ∧
      (h.descent (torusMap J (y, s))).2 = Circle.exp (2 * Real.pi * s) := by
  rw [descent_torusMap]
  exact ⟨rfl, rfl⟩

/-- All iterates of the return map become rotations. -/
theorem map_flow_int (h : IsFibreMap R Φ) (y : fibre J) (n : ℤ) :
    Φ ⟨flow (n * (2 * Real.pi)) y, (flow_int_mem_fibre n).mpr y.2⟩ =
      Complex.exp ((n * (Real.pi / 3) : ℝ) * I) * Φ y := by
  have hstep : ∀ m : ℤ, Φ ⟨flow ((m + 1 : ℤ) * (2 * Real.pi)) y,
      (flow_int_mem_fibre (m + 1)).mpr y.2⟩ = Complex.exp ((Real.pi / 3 : ℝ) * I) *
        Φ ⟨flow (m * (2 * Real.pi)) y, (flow_int_mem_fibre m).mpr y.2⟩ := by
    intro m
    rw [← h.map_monodromy]
    congr 2
    rw [← flow_two_pi, ← flow_add]
    congr 1; push_cast; ring
  have hexp : ∀ m : ℤ, Complex.exp (((m + 1 : ℤ) * (Real.pi / 3) : ℝ) * I) =
      Complex.exp ((Real.pi / 3 : ℝ) * I) * Complex.exp ((m * (Real.pi / 3) : ℝ) * I) := by
    intro m
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  induction n using Int.induction_on with
  | zero =>
    have h0 : (⟨flow ((0 : ℤ) * (2 * Real.pi)) y, (flow_int_mem_fibre 0).mpr y.2⟩ : fibre J) =
        y := Subtype.ext (by simp)
    rw [h0]; simp
  | succ n ih => rw [hstep, ih, hexp, mul_assoc]
  | pred n ih =>
    have h1 := hstep (-n - 1)
    have h2 := hexp (-n - 1)
    simp only [sub_add_cancel] at h1 h2
    rw [ih, h2, mul_assoc] at h1
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h1).symm

/-- The induced map in terms of the flow at an arbitrary time `t`. -/
theorem descent_flow (h : IsFibreMap R Φ) (y : fibre J) (t : ℝ) :
    ((h.descent (cover J (y, t))).1 : ℂ) = Complex.exp ((t / 6 : ℝ) * I) * Φ y ∧
      (h.descent (cover J (y, t))).2 = Circle.exp t := by
  obtain ⟨⟨y', s⟩, hq⟩ := torusMap_surjective J (cover J (y, t))
  have hc : cover J (y', 2 * Real.pi * s) = cover J (y, t) := hq
  obtain ⟨n, h1, h2⟩ := cover_eq_iff.mp hc
  change (y' : ℂ × ℂ) = flow ((-n : ℤ) * (2 * Real.pi)) y at h1
  change 2 * Real.pi * (s : ℝ) = t + n * (2 * Real.pi) at h2
  have h3 : y' = ⟨flow ((-n : ℤ) * (2 * Real.pi)) y, (flow_int_mem_fibre (-n)).mpr y.2⟩ :=
    Subtype.ext h1
  obtain ⟨h4, h5⟩ := h.descent_mk y' s
  rw [← hq]
  refine ⟨?_, ?_⟩
  · rw [h4, h3, h.map_flow_int, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 4
    push_cast
    linarith
  · rw [h5, h2]
    exact Circle.exp_eq_exp.mpr ⟨n, rfl⟩

/-! ### Surjectivity, the core and injectivity -/

theorem descent_surjective (h : IsFibreMap R Φ) : Function.Surjective h.descent := by
  rintro ⟨z, w⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have hz : Complex.exp ((-(t / 6) : ℝ) * I) * z ∈ range Φ := by
    rw [h.range_eq, mem_closedBall_zero_iff, norm_exp_mul]
    exact mem_closedBall_zero_iff.mp z.2
  obtain ⟨y, hy⟩ := hz
  obtain ⟨h1, h2⟩ := h.descent_flow y t
  refine ⟨cover J (y, t), Prod.ext (Subtype.ext ?_) h2⟩
  rw [h1, hy, ← mul_assoc, ← Complex.exp_add]
  simp

theorem descent_mem_core_iff (h : IsFibreMap R Φ) (q : fibre J × unitInterval) :
    h.descent (torusMap J q) ∈ core R ↔ Φ q.1 = 0 := by
  change ((h.descent (torusMap J (q.1, q.2))).1 : ℂ) = 0 ↔ _
  rw [(h.descent_mk q.1 q.2).1]
  simp [Complex.exp_ne_zero]

/-- The preimage of the core is the sweep of the zero fibre. -/
theorem preimage_core (h : IsFibreMap R Φ) : h.descent ⁻¹' core R = sweep Φ := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, rfl⟩ := torusMap_surjective J x
    exact ⟨q, (h.descent_mem_core_iff q).mp hx, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (h.descent_mem_core_iff q).mpr hq

/-- The sweep of the zero fibre is mapped onto the core. -/
theorem image_sweep (h : IsFibreMap R Φ) : h.descent '' sweep Φ = core R := by
  rw [← h.preimage_core, image_preimage_eq _ h.descent_surjective]

/-- The induced map is injective outside the sweep of the zero fibre. -/
theorem descent_injOn (h : IsFibreMap R Φ) : InjOn h.descent (sweep Φ)ᶜ := by
  intro x hx x' hx' he
  obtain ⟨⟨y, t⟩, rfl⟩ := (isQuotientMap_cover J).surjective x
  obtain ⟨⟨y', t'⟩, rfl⟩ := (isQuotientMap_cover J).surjective x'
  obtain ⟨h1, h2⟩ := h.descent_flow y t
  obtain ⟨h1', h2'⟩ := h.descent_flow y' t'
  rw [he] at h1 h2
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp (h2.symm.trans h2')
  have hne : Φ y ≠ 0 := by
    intro h0
    refine hx ?_
    rw [← h.preimage_core]
    change ((h.descent (cover J (y, t))).1 : ℂ) = 0
    rw [he, h1, h0, mul_zero]
  let y'' : fibre J := ⟨flow ((-n : ℤ) * (2 * Real.pi)) y', (flow_int_mem_fibre (-n)).mpr y'.2⟩
  have h3 : Φ y = Φ y'' := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero ((t / 6 : ℝ) * I)) ?_
    rw [← h1, h1', h.map_flow_int, ← mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, hn]
    congr 4
    push_cast
    ring
  have h4 : y = y'' := h.injOn hne (fun h0 => hne (h3.trans h0)) h3
  exact cover_eq_iff.mpr ⟨n, congrArg Subtype.val h4, hn⟩

/-- Two points have the same image if and only if they are equal or lie in the sweep over the
same point of the circle. -/
theorem descent_eq_iff (h : IsFibreMap R Φ) {x x' : region J} :
    h.descent x = h.descent x' ↔
      x = x' ∨ x ∈ sweep Φ ∧ x' ∈ sweep Φ ∧ (h.descent x).2 = (h.descent x').2 := by
  constructor
  · intro he
    by_cases hx : x ∈ sweep Φ
    · refine Or.inr ⟨hx, ?_, congrArg Prod.snd he⟩
      rw [← h.preimage_core] at hx ⊢
      rwa [mem_preimage, ← he]
    · refine Or.inl (h.descent_injOn hx (fun hx' => hx ?_) he)
      rw [← h.preimage_core] at hx' ⊢
      rwa [mem_preimage, he]
  · rintro (rfl | ⟨hx, hx', he⟩)
    · rfl
    · rw [← h.preimage_core] at hx hx'
      have h1 : ((h.descent x).1 : ℂ) = 0 := hx
      have h2 : ((h.descent x').1 : ℂ) = 0 := hx'
      exact Prod.ext (Subtype.ext (h1.trans h2.symm)) he

/-! ### The fibre at time zero and the other fibres -/

/-- The fibre at time zero lies over `1`, and there the induced map is `Φ`. -/
theorem descent_fibreIncl (h : IsFibreMap R Φ) (y : fibre J) :
    h.descent (fibreIncl J y) = (⟨Φ y, h.mem_closedBall y⟩, 1) := by
  have h0 : fibreIncl J y = cover J (y, 0) := Subtype.ext (flow_zero _).symm
  obtain ⟨h1, h2⟩ := h.descent_flow y 0
  rw [h0]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [h1]; simp
  · rw [h2]; simp

/-- The coordinate on the circle is the argument of `f`. -/
theorem descent_snd (h : IsFibreMap R Φ) (x : region J) : (h.descent x).2 = angle J x := by
  obtain ⟨⟨y, t⟩, rfl⟩ := (isQuotientMap_cover J).surjective x
  rw [(h.descent_flow y t).2]
  exact (mem_angular_iff _ _).mp (flow_mem_angular y.2 t)

/-- The points over `1` are exactly the points of the fibre at time zero. -/
theorem descent_snd_eq_one_iff (h : IsFibreMap R Φ) (x : region J) :
    (h.descent x).2 = 1 ↔ (x : ℂ × ℂ) ∈ fibre J := by
  rw [h.descent_snd]
  refine ⟨fun hx => ?_, angle_eq_one⟩
  have h1 := (mem_angular_iff x 0).mpr (by rw [Circle.exp_zero, hx])
  simpa using flow_neg_mem_fibre h1

/-- The fibre at time zero is mapped onto the disc over `1`. -/
theorem image_fibre (h : IsFibreMap R Φ) :
    h.descent '' {x | (x : ℂ × ℂ) ∈ fibre J} = {p | p.2 = 1} := by
  have h1 : {x : region J | (x : ℂ × ℂ) ∈ fibre J} = h.descent ⁻¹' {p | p.2 = 1} := by
    ext x; exact (h.descent_snd_eq_one_iff x).symm
  rw [h1, image_preimage_eq _ h.descent_surjective]

/-- The distance from the core is constant along the flow. -/
theorem norm_descent (h : IsFibreMap R Φ) (y : fibre J) (t : ℝ) :
    ‖((h.descent (cover J (y, t))).1 : ℂ)‖ = ‖Φ y‖ := by
  rw [(h.descent_flow y t).1, norm_exp_mul]

/-! ### The homeomorphism outside the sweep -/

theorem isClosedMap_descent (h : IsFibreMap R Φ) [CompactSpace (region J)] :
    IsClosedMap h.descent :=
  h.descent.continuous.isClosedMap

theorem isClosed_sweep (h : IsFibreMap R Φ) : IsClosed (sweep Φ) := by
  rw [← h.preimage_core]
  refine IsClosed.preimage h.descent.continuous ?_
  exact isClosed_eq (continuous_subtypeVal.comp continuous_fst) continuous_const

/-- If `region J` is compact, then the induced map is a homeomorphism from the complement of
the sweep of the zero fibre onto the complement of the core. -/
def offCore (h : IsFibreMap R Φ) [CompactSpace (region J)] :
    ((sweep Φ)ᶜ : Set (region J)) ≃ₜ ((core R)ᶜ : Set (closedBall (0 : ℂ) R × Circle)) :=
  (Homeomorph.setCongr (by rw [← h.preimage_core, preimage_compl])).trans
    (Equiv.toHomeomorphOfContinuousClosed
      (Equiv.ofBijective ((core R)ᶜ.restrictPreimage h.descent) (by
        refine ⟨fun x x' he => Subtype.ext ?_, h.descent_surjective.restrictPreimage _⟩
        have hs : ∀ z : h.descent ⁻¹' (core R)ᶜ, (z : region J) ∈ (sweep Φ)ᶜ := fun z => by
          rw [← h.preimage_core]; exact z.2
        exact h.descent_injOn (hs x) (hs x') (congrArg Subtype.val he)))
      h.descent.continuous.restrictPreimage
      (h.isClosedMap_descent.restrictPreimage _))

theorem offCore_apply (h : IsFibreMap R Φ) [CompactSpace (region J)]
    (x : ((sweep Φ)ᶜ : Set (region J))) :
    (h.offCore x : closedBall (0 : ℂ) R × Circle) = h.descent x := rfl

end IsFibreMap

/-! ### Compactness -/

theorem isCompact_threeSphere : IsCompact threeSphere := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (isBounded_iff_forall_norm_le).mpr ⟨1, fun x hx => ?_⟩
    have h1 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1 := hx
    refine max_le ?_ ?_
    · nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖]
    · nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖]

/-- If `J` is closed and does not contain `0`, then `region J` is compact. -/
theorem isCompact_region {J : Set ℝ} (hJ : IsClosed J) (h0 : (0 : ℝ) ∉ J) :
    IsCompact (region J) := by
  have h1 : region J = threeSphere ∩ (fun x => ‖poly x‖) ⁻¹' J := by
    ext x
    refine ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, fun h2 => h0 ?_, hx.2⟩⟩
    have h3 : ‖poly x‖ ∈ J := hx.2
    rwa [h2, norm_zero] at h3
  rw [h1]
  exact isCompact_threeSphere.inter_right (hJ.preimage (by fun_prop))

/-- The exterior `X = S ∖ {|f| < ε}` of the open tube is compact. -/
theorem isCompact_region_Ici {ε : ℝ} (hε : 0 < ε) : IsCompact (region (Ici ε)) :=
  isCompact_region isClosed_Ici (fun h0 => absurd (mem_Ici.mp h0) (not_le.mpr hε))

theorem compactSpace_region_Ici {ε : ℝ} (hε : 0 < ε) : CompactSpace (region (Ici ε)) :=
  isCompact_iff_compactSpace.mp (isCompact_region_Ici hε)

/-- The core is an embedded circle. -/
theorem core_eq_range {R : ℝ} (hR : 0 < R) :
    core R = range fun w : Circle => ((⟨0, mem_closedBall_self hR.le⟩, w) :
      closedBall (0 : ℂ) R × Circle) := by
  ext p
  refine ⟨fun hp => ⟨p.2, Prod.ext (Subtype.ext (Eq.symm hp)) rfl⟩, ?_⟩
  rintro ⟨w, rfl⟩
  rfl

/-- The exterior `X` of the tube is mapped onto the solid torus. The map is
`(e^{it/6} Φ(y), e^{it})` at the point `flow t y`. It maps the sweep of the zero fibre onto the
core circle and is a homeomorphism between the complements of these two sets. -/
theorem exists_exterior_map {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {Φ : fibre (Ici ε) → ℂ}
    (h : IsFibreMap R Φ) :
    ∃ Y : C(region (Ici ε), closedBall (0 : ℂ) R × Circle),
      (∀ (y : fibre (Ici ε)) (t : ℝ), ((Y (cover (Ici ε) (y, t))).1 : ℂ) =
        Complex.exp ((t / 6 : ℝ) * I) * Φ y ∧ (Y (cover (Ici ε) (y, t))).2 = Circle.exp t) ∧
      Function.Surjective Y ∧
      Y '' sweep Φ = range (fun w : Circle => ((⟨0, mem_closedBall_self hR.le⟩, w) :
        closedBall (0 : ℂ) R × Circle)) ∧
      Y ⁻¹' core R = sweep Φ ∧
      ∃ e : ((sweep Φ)ᶜ : Set (region (Ici ε))) ≃ₜ
          ((core R)ᶜ : Set (closedBall (0 : ℂ) R × Circle)),
        ∀ x, (e x : closedBall (0 : ℂ) R × Circle) = Y x := by
  have := compactSpace_region_Ici hε
  exact ⟨h.descent, h.descent_flow, h.descent_surjective,
    h.image_sweep.trans (core_eq_range hR), h.preimage_core, h.offCore, h.offCore_apply⟩

end Trefoil
end Elastic
