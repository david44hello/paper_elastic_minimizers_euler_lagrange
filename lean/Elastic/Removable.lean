-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Gluing

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

variable {n : ℕ}

/-! ### Removing a compact null set

Let `Y` be a continuous map that is the identity outside a bounded set and continuously
differentiable off a compact null set `Z`. Suppose that the trace of `Y` on `Z` extends to a
continuously differentiable map near `Z`, and that the classical Jacobian matrix of `Y` is
locally integrable. We show that the classical Jacobian matrix is the weak gradient of `Y` on
the whole space.

The extension is modified to a map `G` of class `C¹` on the whole space that is the identity
far away. Then `Y - G` is continuous and zero on the frontier of a large ball without `Z`, so
the extension by zero of its classical derivative is the weak derivative. -/

/-- The Jacobian matrix depends only on the germ of the map. -/
theorem jac_of_germ {f g : Space n → Space n} {x : Space n} (h : f =ᶠ[𝓝 x] g) :
    jac f x = jac g x := by
  unfold jac
  rw [h.fderiv_eq]

/-- On an open set a map of class `C¹` has its classical Jacobian matrix as weak gradient. -/
theorem weakGradient_classical {U : Set (Space n)} (hU : IsOpen U)
    {f : Space n → Space n} (hf : ContDiffOn ℝ 1 f U) : weakGradient U (smoothField f) := by
  intro φ hφ i j
  obtain ⟨G, hG, -, he⟩ := smooth_cutoff hφ.2.1 hU hφ.2.2 hf
  have h := weakGradient_smoothField U hG φ hφ i j
  have hl : ∀ x, G x i * fderiv ℝ φ x (basisVec j) = f x i * fderiv ℝ φ x (basisVec j) := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [(he x hx).eq_of_nhds]
    · have hz : fderiv ℝ φ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hh => hx (tsupport_fderiv_subset ℝ hh)
      simp [hz]
  have hr : ∀ x, jac G x i j * φ x = jac f x i j * φ x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · rw [jac_of_germ (he x hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  simp only [smoothField] at h ⊢
  simp_rw [hl, hr] at h
  exact h

private theorem measurable_off_null {E : Type} [NormedAddCommGroup E] {Z : Set (Space n)}
    (hZ : IsClosed Z) (h0 : volume Z = 0) {F : Space n → E} (hF : ContinuousOn F Zᶜ) :
    AEStronglyMeasurable F volume := by
  have hm := hF.aestronglyMeasurable (μ := volume) hZ.measurableSet.compl
  rwa [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.mp h0)] at hm

private theorem integrable_entry {f : Space n → Space n} (hf : ContDiff ℝ 1 f)
    {K : Set (Space n)} (hK : IsCompact K) (i j : Fin n) :
    IntegrableOn (fun x => jac f x i j) K :=
  ((entryCLM i j).continuous.comp (continuous_jac hf)).continuousOn.integrableOn_compact hK

private theorem memLp_one_subset {E : Type} [NormedAddCommGroup E] {F : Space n → E}
    {p : ℝ} (hp : 1 ≤ p) {U K : Set (Space n)} (hK : IsCompact K) (hU : U ⊆ K)
    (hF : MemLp F (.ofReal p) (volume.restrict K)) :
    MemLp F (.ofReal 1) (volume.restrict U) := by
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hF.mono_exponent (ENNReal.ofReal_le_ofReal hp)).mono_measure
    (Measure.restrict_mono hU le_rfl)

/-- The classical Jacobian matrix is measurable if the map is `C¹` off a closed null set. -/
theorem jac_aestronglyMeasurable {Z : Set (Space n)} (hZ : IsClosed Z) (h0 : volume Z = 0)
    {Y : Space n → Space n} (hY : ContDiffOn ℝ 1 Y Zᶜ) :
    AEStronglyMeasurable (jac Y) volume := by
  have hd := hY.continuousOn_fderiv_of_isOpen hZ.isOpen_compl le_rfl
  have hc : ContinuousOn (jac Y) Zᶜ := by
    rw [continuousOn_iff_continuous_domRestrict] at hd ⊢
    refine continuous_matrix fun i j => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hd.clm_apply continuous_const)
  exact measurable_off_null hZ h0 hc

/-- An extension near a compact set can be replaced by a map of class `C¹` on the whole space
that has the same germs on the compact set and is the identity far away. -/
theorem extension_identity {Z N : Set (Space n)} (hZ : IsCompact Z) (hN : IsOpen N)
    (hZN : Z ⊆ N) {g : Space n → Space n} (hg : ContDiffOn ℝ 1 g N) :
    ∃ G : Space n → Space n, ContDiff ℝ 1 G ∧ (∀ x ∈ Z, G =ᶠ[𝓝 x] g) ∧
      ∃ R : ℝ, ∀ x ∉ closedBall (0 : Space n) R, G x = x := by
  obtain ⟨H, hH, hHc, he⟩ := smooth_cutoff hZ hN hZN (h := fun x => g x - x)
    (hg.sub contDiffOn_id)
  obtain ⟨R, hR⟩ := hHc.isCompact.isBounded.subset_closedBall (0 : Space n)
  refine ⟨fun x => H x + x, hH.add contDiff_id, fun x hx => ?_, R, fun x hx => ?_⟩
  · filter_upwards [he x hx] with z hz
    rw [hz, sub_add_cancel]
  · change H x + x = x
    rw [image_eq_zero_of_notMem_tsupport fun hh => hx (hR hh), zero_add]

/-- **Removable null sets.** The classical Jacobian matrix off `Z` is the weak gradient on the
whole space. -/
theorem weakGradient_removable {Z Q : Set (Space n)} (hZ : IsCompact Z) (h0 : volume Z = 0)
    {Y : Space n → Space n} (hc : Continuous Y) (hY : ContDiffOn ℝ 1 Y Zᶜ)
    (hQ : Bornology.IsBounded Q) (hfix : ∀ x ∉ Q, Y x = x)
    (hloc : ∀ K : Set (Space n), IsCompact K → ∀ i j, IntegrableOn (fun x => jac Y x i j) K)
    (hext : ∃ (g : Space n → Space n) (N : Set (Space n)), IsOpen N ∧ Z ⊆ N ∧
      ContDiffOn ℝ 1 g N ∧ EqOn Y g Z) :
    weakGradient univ (smoothField Y) := by
  obtain ⟨g, N, hN, hZN, hg, hgZ⟩ := hext
  obtain ⟨G, hG, hGg, R₁, hR₁⟩ := extension_identity hZ hN hZN hg
  obtain ⟨R₂, hR₂⟩ := hQ.subset_closedBall (0 : Space n)
  let r : ℝ := max R₁ R₂
  let U : Set (Space n) := ball 0 (r + 1) \ Z
  have hU : IsOpen U := isOpen_ball.sdiff hZ.isClosed
  have hb : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
  have hUZ : U ⊆ Zᶜ := fun x hx => hx.2
  have hUB : U ⊆ closedBall 0 (r + 1) := sdiff_subset.trans ball_subset_closedBall
  have hfar : ∀ x : Space n, r < ‖x‖ → Y x = G x := by
    intro x hx
    rw [hfix x fun hh => ?_, hR₁ x fun hh => ?_]
    · exact absurd (mem_closedBall_zero_iff.mp hh) (not_le.mpr ((le_max_left _ _).trans_lt hx))
    · exact absurd (mem_closedBall_zero_iff.mp (hR₂ hh))
        (not_le.mpr ((le_max_right _ _).trans_lt hx))
  have hnorm : ∀ x ∉ U, x ∉ Z → r < ‖x‖ := by
    intro x hx hxZ
    have hball : x ∉ ball (0 : Space n) (r + 1) := fun hh => hx ⟨hh, hxZ⟩
    rw [mem_ball_zero_iff, not_lt] at hball
    linarith
  have hout : ∀ x ∉ U, Y x = G x := by
    intro x hx
    by_cases hxZ : x ∈ Z
    · rw [hgZ hxZ, (hGg x hxZ).eq_of_nhds]
    · exact hfar x (hnorm x hx hxZ)
  have hjout : ∀ x ∉ U, x ∉ Z → jac Y x = jac G x := by
    intro x hx hxZ
    refine jac_of_germ ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hnorm x hx hxZ)]
      with z hz
    exact hfar z hz
  intro φ hφ i j
  let P : Space n →L[ℝ] ℝ := EuclideanSpace.proj i
  let u : Space n → ℝ := fun x => Y x i - G x i
  let v : Space n → ℝ := fun x => jac Y x i j - jac G x i j
  have hcu : Continuous u := (P.continuous.comp hc).sub (P.continuous.comp hG.continuous)
  have hu0 : EqOn u 0 (frontier U) := by
    intro x hx
    rw [hU.frontier_eq] at hx
    simp only [u, hout x hx.2, sub_self, Pi.zero_apply]
  have hw : weakPartial U u v j := by
    intro ψ hψ
    have h := weakGradient_classical hU ((hY.mono hUZ).sub hG.contDiffOn) ψ hψ i j
    refine h.trans (congrArg Neg.neg (setIntegral_congr_fun hU.measurableSet fun x hx => ?_))
    have hdY : DifferentiableAt ℝ Y x :=
      (hY.contDiffAt (hZ.isClosed.isOpen_compl.mem_nhds (hUZ hx))).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ G x := (hG.differentiable one_ne_zero) x
    change jac (Y - G) x i j * ψ x = (jac Y x i j - jac G x i j) * ψ x
    congr 1
    simp only [jac, Matrix.of_apply, fderiv_sub hdY hdG]
    rfl
  have hcB : IsCompact (closedBall (0 : Space n) (r + 1)) := isCompact_closedBall _ _
  have hui : IntegrableOn u U := (hcu.continuousOn.integrableOn_compact hcB).mono_set hUB
  have hvi : IntegrableOn v U :=
    ((hloc _ hcB i j).mono_set hUB).sub ((integrable_entry hG hcB i j).mono_set hUB)
  have h₁ := weakPartial_indicator hU hb hcu.continuousOn hu0 hw hui hvi φ hφ
  have h₂ := weakGradient_smoothField univ hG φ hφ i j
  have heq : ∀ x, Y x i = U.indicator u x + G x i := by
    intro x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (sub_add_cancel _ _).symm
    · rw [indicator_of_notMem hx, zero_add, hout x hx]
  have heq' : ∀ᵐ x, jac Y x i j = U.indicator v x + jac G x i j := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hxZ
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact (sub_add_cancel _ _).symm
    · rw [indicator_of_notMem hx, zero_add, hjout x hx hxZ]
  have hφ' : Continuous fun x => fderiv ℝ φ x (basisVec j) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφc := hφ.2.1.fderiv_apply ℝ (basisVec j)
  have hi₁ : Integrable fun x => U.indicator u x * fderiv ℝ φ x (basisVec j) :=
    ((integrable_indicator_iff hU.measurableSet).mpr hui).mul_of_top_left
      (hφ'.memLp_top_of_hasCompactSupport hφc _)
  have hi₂ : Integrable fun x => U.indicator v x * φ x :=
    ((integrable_indicator_iff hU.measurableSet).mpr hvi).mul_of_top_left
      (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 _)
  have hi₃ : Integrable fun x => G x i * fderiv ℝ φ x (basisVec j) :=
    ((P.continuous.comp hG.continuous).mul hφ').integrable_of_hasCompactSupport hφc.mul_left
  have hi₄ : Integrable fun x => jac G x i j * φ x :=
    (((entryCLM i j).continuous.comp (continuous_jac hG)).mul
      hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left
  simp only [smoothField, setIntegral_univ] at h₁ h₂ ⊢
  calc (∫ x, Y x i * fderiv ℝ φ x (basisVec j))
      = ∫ x, (U.indicator u x * fderiv ℝ φ x (basisVec j) +
          G x i * fderiv ℝ φ x (basisVec j)) := by simp_rw [heq, add_mul]
    _ = -∫ x, (U.indicator v x * φ x + jac G x i j * φ x) := by
        rw [integral_add hi₁ hi₃, integral_add hi₂ hi₄, h₁, h₂, neg_add]
    _ = -∫ x, jac Y x i j * φ x := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [heq'] with x hx
        rw [hx, add_mul]

/-! ### Fields of the Sobolev extension class -/

/-- A global field of the extension class is in `W^{1,1}` of each bounded set, in particular of each
bounded open set. -/
theorem globalField.sobolev_bounded {p : ℝ} (hp : 3 < p) {Y : Field 3} (hY : globalField p Y)
    {U : Set (Space 3)} (hb : Bornology.IsBounded U) : sobolev U 1 Y := by
  have hK : IsCompact (closure U) := hb.isCompact_closure
  refine ⟨?_, memLp_one_subset (by linarith : 1 ≤ p) hK subset_closure
    (memLp_of_bound_power (by linarith) (hY.2.2.1.restrict (s := closure U))
      (hY.2.2.2.1 _ hK)), ?_⟩
  · rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact (hY.1.continuousOn.integrableOn_compact hK).mono_set subset_closure
  · intro φ hφ i j
    have h := hY.2.1 φ ⟨hφ.1, hφ.2.1, subset_univ _⟩ i j
    simp only [setIntegral_univ] at h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, h,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro x hx
      rw [image_eq_zero_of_notMem_tsupport fun hh => hx (hφ.2.2 hh), mul_zero]
    · intro x hx
      have hz : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hh =>
        hx (hφ.2.2 (tsupport_fderiv_subset ℝ hh))
      simp [hz]

/-- Weak gluing in Step 4 of Proposition 4.1, using global continuity, agreement
with the identity outside a ball, classical derivative estimates away from
the compact null set Z and a continuously differentiable extension on Z. -/
theorem globalField_removable {p : ℝ} (hp : 3 < p) {Z : Set (Space 3)} (hZ : IsCompact Z)
    (h0 : volume Z = 0) {Y : Space 3 → Space 3} (hc : Continuous Y)
    (hY : ContDiffOn ℝ 1 Y Zᶜ) (hfix : ∃ (a : Space 3) (R : ℝ), ∀ x ∉ closedBall a R, Y x = x)
    (hE : ∀ K : Set (Space 3), IsCompact K →
      (∫⁻ x in K, ENNReal.ofReal (‖jac Y x‖ ^ p)) < ∞)
    (hd : ∀ᵐ x, 0 < (jac Y x).det)
    (hext : ∃ (g : Space 3 → Space 3) (N : Set (Space 3)), IsOpen N ∧ Z ⊆ N ∧
      ContDiffOn ℝ 1 g N ∧ EqOn Y g Z) :
    globalField p (smoothField Y) := by
  obtain ⟨a, R, hfix⟩ := hfix
  have hm := jac_aestronglyMeasurable hZ.isClosed h0 hY
  have h1 : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ p)
  refine ⟨hc, weakGradient_removable hZ h0 hc hY isBounded_closedBall hfix ?_ hext, hm, hE, hd⟩
  intro K hK i j
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hK' := memLp_of_bound_power (by linarith : 0 < p) (hm.restrict (s := K)) (hE K hK)
  exact (entryCLM i j).integrable_comp (hK'.integrable h1)

/-- The same data give a field in `W^{1,1}` of each bounded set, in particular of each
bounded open set. -/
theorem sobolev_removable {p : ℝ} (hp : 3 < p) {Z : Set (Space 3)} (hZ : IsCompact Z)
    (h0 : volume Z = 0) {Y : Space 3 → Space 3} (hc : Continuous Y)
    (hY : ContDiffOn ℝ 1 Y Zᶜ) (hfix : ∃ (a : Space 3) (R : ℝ), ∀ x ∉ closedBall a R, Y x = x)
    (hE : ∀ K : Set (Space 3), IsCompact K →
      (∫⁻ x in K, ENNReal.ofReal (‖jac Y x‖ ^ p)) < ∞)
    (hd : ∀ᵐ x, 0 < (jac Y x).det)
    (hext : ∃ (g : Space 3 → Space 3) (N : Set (Space 3)), IsOpen N ∧ Z ⊆ N ∧
      ContDiffOn ℝ 1 g N ∧ EqOn Y g Z)
    {U : Set (Space 3)} (hb : Bornology.IsBounded U) :
    sobolev U 1 (smoothField Y) :=
  (globalField_removable hp hZ h0 hc hY hfix hE hd hext).sobolev_bounded hp hb

end Elastic
