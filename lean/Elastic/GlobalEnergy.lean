-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions
public import Elastic.ChartEnergy
public import Elastic.Removable

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-! ### The global energy estimate in Step 4 of Proposition 4.1

The source chart `Φ` is defined on the closed parameter rectangle
`C = [0,R] × [0,2π] × [0,2π]` with coordinates `(ρ,θ,τ)`. It may identify points of
different faces, but it is bi-Lipschitz near each point of `C`. The singular set is
`Z = Φ({ρ = 0})`, and `Φ(C)` is a neighbourhood of `Z`. On `C` the map `Y` is given by
`Y ∘ Φ = Ψ ∘ sectorMap b`.

Near each point of `C` the faces are null sets, and so are their images. On the rest the
chart estimate applies. Since `C` is compact, finitely many of these pieces cover `Φ(C)`.
Outside a neighbourhood of `Z` all quantities are bounded on compact sets. -/

/-- The closed parameter rectangle `[0,R] × [0,2π] × [0,2π]`. -/
def chartBox (R : ℝ) : Set (Space 3) :=
  {x | x 0 ∈ Icc 0 R ∧ x 1 ∈ Icc 0 (2 * Real.pi) ∧ x 2 ∈ Icc 0 (2 * Real.pi)}

/-- The open parameter rectangle. -/
def chartInterior (R : ℝ) : Set (Space 3) :=
  sectorBox R 0 (2 * Real.pi) 0 (2 * Real.pi)

/-- The face `ρ = 0` of the parameter rectangle. -/
def chartSlice (R : ℝ) : Set (Space 3) := {x ∈ chartBox R | x 0 = 0}

/-- Every point of `C` has an open neighbourhood `O` such that `Φ` satisfies Lipschitz
bounds from above and from below on `O ∩ C`. -/
def locallyBilipschitz (Φ : Space 3 → Space 3) (C : Set (Space 3)) : Prop :=
  ∀ x ∈ C, ∃ (O : Set (Space 3)) (L L' : ℝ), IsOpen O ∧ x ∈ O ∧ 0 ≤ L ∧ 0 < L' ∧
    ∀ y ∈ O ∩ C, ∀ z ∈ O ∩ C,
      dist (Φ y) (Φ z) ≤ L * dist y z ∧ dist y z ≤ L' * dist (Φ y) (Φ z)

/-! ### The parameter rectangle -/

theorem isCompact_chartBox (R : ℝ) : IsCompact (chartBox R) := by
  let sides : Fin 3 → Set ℝ := ![Icc 0 R, Icc 0 (2 * Real.pi), Icc 0 (2 * Real.pi)]
  have compact_sides : IsCompact (univ.pi sides) := by
    refine isCompact_univ_pi fun i => ?_
    fin_cases i <;> exact isCompact_Icc
  have box_eq : chartBox R =
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph ⁻¹' (univ.pi sides) := by
    ext x
    simp [chartBox, sides, Fin.forall_fin_succ]
  rw [box_eq]
  exact (Homeomorph.isCompact_preimage _).2 compact_sides

theorem isCompact_chartSlice (R : ℝ) : IsCompact (chartSlice R) :=
  (isCompact_chartBox R).inter_right
    (isClosed_eq (by fun_prop : Continuous fun x : Space 3 => x 0) continuous_const)

theorem isOpen_chartInterior (R : ℝ) : IsOpen (chartInterior R) :=
  isOpen_sectorBox _ _ _ _ _

theorem chartInterior_subset (R : ℝ) : chartInterior R ⊆ chartBox R := fun _ hx =>
  ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1, Ioo_subset_Icc_self hx.2.2⟩

/-- Coordinate planes are null sets. -/
theorem volume_coordinate_plane (i : Fin 3) (c : ℝ) :
    volume {x : Space 3 | x i = c} = 0 := by
  have plane : volume {f : Fin 3 → ℝ | f i = c} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin 3)).quasiMeasurePreserving.preimage_null plane

theorem volume_chartSlice (R : ℝ) : volume (chartSlice R) = 0 :=
  measure_mono_null (fun _ hx => hx.2) (volume_coordinate_plane 0 0)

/-- The faces of the parameter rectangle are null sets. -/
theorem volume_chart_faces (R : ℝ) : volume (chartBox R \ chartInterior R) = 0 := by
  have cover : chartBox R \ chartInterior R ⊆
      ({x | x 0 = 0} ∪ {x | x 0 = R}) ∪ (({x | x 1 = 0} ∪ {x | x 1 = 2 * Real.pi}) ∪
        ({x | x 2 = 0} ∪ {x | x 2 = 2 * Real.pi})) := by
    rintro x ⟨hx, hxi⟩
    by_contra outside
    simp only [mem_union, mem_ofPred_eq, not_or] at outside
    obtain ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩, h2, h2'⟩ := outside
    exact hxi ⟨⟨hx.1.1.lt_of_ne' h0, hx.1.2.lt_of_ne h0'⟩,
      ⟨hx.2.1.1.lt_of_ne' h1, hx.2.1.2.lt_of_ne h1'⟩,
      ⟨hx.2.2.1.lt_of_ne' h2, hx.2.2.2.lt_of_ne h2'⟩⟩
  refine measure_mono_null cover ?_
  simp only [measure_union_null_iff, volume_coordinate_plane, and_self]

/-! ### Null sets and the source chart -/

/-- A Lipschitz map of the space into itself maps null sets to null sets. -/
theorem volume_lipschitz_image {f : Space 3 → Space 3} {S : Set (Space 3)} {L : ℝ}
    (hL : 0 ≤ L) (upper : ∀ y ∈ S, ∀ z ∈ S, dist (f y) (f z) ≤ L * dist y z)
    (h0 : volume S = 0) : volume (f '' S) = 0 := by
  have lipschitz : LipschitzOnWith ⟨L, hL⟩ f S := LipschitzOnWith.of_dist_le_mul upper
  let ν : Measure (Space 3) := μH[Module.finrank ℝ (Space 3)]
  have null : ν S = 0 := Measure.absolutelyContinuous_isAddHaarMeasure ν volume h0
  have bound := lipschitz.hausdorffMeasure_image_le (d := Module.finrank ℝ (Space 3))
    (Nat.cast_nonneg _)
  have image_null : ν (f '' S) = 0 := by
    refine le_antisymm (bound.trans ?_) zero_le
    change _ * ν S ≤ 0
    rw [null, mul_zero]
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume ν image_null

/-- A locally Lipschitz chart maps null subsets of a compact set to null sets. -/
theorem volume_chart_image {Φ : Space 3 → Space 3} {C S : Set (Space 3)}
    (hΦ : locallyBilipschitz Φ C) (hS : IsCompact S) (hSC : S ⊆ C) (h0 : volume S = 0) :
    volume (Φ '' S) = 0 := by
  refine hS.induction_on (p := fun T => volume (Φ '' T) = 0) (by simp)
    (fun T₁ T₂ hT h => measure_mono_null (image_mono hT) h)
    (fun T₁ T₂ h₁ h₂ => by rw [image_union]; exact measure_union_null h₁ h₂) ?_
  intro x hx
  obtain ⟨O, L, L', hO, hxO, hL, -, bounds⟩ := hΦ x (hSC hx)
  refine ⟨O ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin, ?_⟩
  exact volume_lipschitz_image hL
    (fun y hy z hz => (bounds y ⟨hy.1, hSC hy.2⟩ z ⟨hz.1, hSC hz.2⟩).1)
    (measure_mono_null inter_subset_right h0)

theorem locallyBilipschitz.continuousOn {Φ : Space 3 → Space 3} {C : Set (Space 3)}
    (hΦ : locallyBilipschitz Φ C) : ContinuousOn Φ C := by
  intro x hx
  obtain ⟨O, L, L', hO, hxO, hL, -, bounds⟩ := hΦ x hx
  have lipschitz : LipschitzOnWith ⟨L, hL⟩ Φ (O ∩ C) :=
    LipschitzOnWith.of_dist_le_mul fun y hy z hz => (bounds y hy z hz).1
  exact (lipschitz.continuousOn x ⟨hxO, hx⟩).mono_of_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin)

/-! ### Energy near the singular set -/

theorem continuous_sectorMap {b : ℝ} (hb : 0 ≤ b) : Continuous (sectorMap b) := by
  have power : Continuous fun x : Space 3 => x 0 ^ b :=
    (Real.continuous_rpow_const hb).comp (by fun_prop)
  have cosine : Continuous fun x : Space 3 => Real.cos (x 1) := by fun_prop
  have sine : Continuous fun x : Space 3 => Real.sin (x 1) := by fun_prop
  have height : Continuous fun x : Space 3 => x 2 := by fun_prop
  unfold sectorMap
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact power.mul cosine
  · exact (power.mul sine).neg
  · exact height

/-- The energy estimate on an open part `D` of the parameter rectangle on which the source
chart is bi-Lipschitz. -/
theorem lintegral_chart_part {p s b R L L' : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hb : 0 < b)
    (hb1 : b < 1) (hpb : p * (1 - b) < 1) (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) (hR1 : R ≤ 1)
    (hL : 0 ≤ L) (hL' : 0 < L') {Φ Ψ Y : Space 3 → Space 3} {D V K : Set (Space 3)}
    (hD : IsOpen D) (hDC : D ⊆ chartInterior R) (hΦ : ContDiffOn ℝ 1 Φ D)
    (bounds : ∀ y ∈ D, ∀ z ∈ D,
      dist (Φ y) (Φ z) ≤ L * dist y z ∧ dist y z ≤ L' * dist (Φ y) (Φ z))
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hdet : ∀ y ∈ K, (jac Ψ y).det ≠ 0) (hmaps : MapsTo (sectorMap b) D K)
    (hY : ∀ x ∈ D, Y (Φ x) = Ψ (sectorMap b x)) :
    ∫⁻ z in Φ '' D, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞ := by
  obtain ⟨M, m, -, hm, target⟩ := exists_chart_bounds_of_isCompact hV hK hKV hΨ hdet
  have source (x : Space 3) (hx : x ∈ D) := chart_bounds_of_bilipschitz hD hx
    ((hΦ.contDiffAt (hD.mem_nhds hx)).differentiableAt one_ne_zero) hL hL'
    (fun y hy z hz => (bounds y hy z hz).1) (fun y hy z hz => (bounds y hy z hz).2)
  have injective : InjOn Φ D := fun y hy z hz equal => by
    have bound := (bounds y hy z hz).2
    rw [equal, dist_self, mul_zero] at bound
    exact dist_le_zero.1 bound
  have model : ∫⁻ x in D, ENNReal.ofReal (singularDensity p s (jac (sectorMap b) x)) < ∞ :=
    (lintegral_mono_set hDC).trans_lt
      (lintegral_sector_energy_lt_top hp hb hb1 hpb hsb hR hR1 _ _ _ _)
  exact (lintegral_sector_chart_image_le hD
    (hDC.trans (sectorBox_subset_pos _ _ _ _ _)) hp hs (lt_max_of_lt_right one_pos) hm
    (by positivity : 0 < ((Real.sqrt 3 * L') ^ 3)⁻¹) hΦ injective
    (fun x hx => (source x hx).1.trans (le_max_left _ 1)) (fun x hx => (source x hx).2)
    (fun x hx => (target _ (hmaps hx)).1) (fun x hx => (target _ (hmaps hx)).2.1)
    (fun x hx => (target _ (hmaps hx)).2.2) hY).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top model)

/-- The energy on the image of the whole parameter rectangle is finite. -/
theorem lintegral_chartBox_image {p s b R : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hb : 0 < b)
    (hb1 : b < 1) (hpb : p * (1 - b) < 1) (hsb : s * (2 * b - 1) < 1) (hR : 0 < R) (hR1 : R ≤ 1)
    {Φ Ψ Y : Space 3 → Space 3} {V : Set (Space 3)}
    (hlip : locallyBilipschitz Φ (chartBox R)) (hΦ : ContDiffOn ℝ 1 Φ (chartInterior R))
    (hV : IsOpen V) (hKV : sectorMap b '' chartBox R ⊆ V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hdet : ∀ y ∈ sectorMap b '' chartBox R, (jac Ψ y).det ≠ 0)
    (hY : ∀ x ∈ chartInterior R, Y (Φ x) = Ψ (sectorMap b x)) :
    ∫⁻ z in Φ '' chartBox R, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞ := by
  have hK : IsCompact (sectorMap b '' chartBox R) :=
    (isCompact_chartBox R).image (continuous_sectorMap hb.le)
  refine (isCompact_chartBox R).induction_on
    (p := fun T => ∫⁻ z in Φ '' T, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞)
    (by simp) (fun T₁ T₂ hT h => (lintegral_mono_set (image_mono hT)).trans_lt h)
    (fun T₁ T₂ h₁ h₂ => ?_) fun x hx => ?_
  · rw [image_union]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h₁, h₂⟩)
  obtain ⟨O, L, L', hO, hxO, hL, hL', bounds⟩ := hlip x hx
  refine ⟨O ∩ chartBox R,
    inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin, ?_⟩
  have regular : ∫⁻ z in Φ '' (O ∩ chartInterior R),
      ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞ :=
    lintegral_chart_part hp hs hb hb1 hpb hsb hR hR1 hL hL' (hO.inter (isOpen_chartInterior R))
      inter_subset_right (hΦ.mono inter_subset_right)
      (fun y hy z hz => bounds y ⟨hy.1, chartInterior_subset R hy.2⟩ z
        ⟨hz.1, chartInterior_subset R hz.2⟩)
      hV hK hKV hΨ hdet (fun y hy => mem_image_of_mem _ (chartInterior_subset R hy.2))
      fun y hy => hY y hy.2
  have faces : volume (Φ '' (O ∩ (chartBox R \ chartInterior R))) = 0 :=
    volume_lipschitz_image hL
      (fun y hy z hz => (bounds y ⟨hy.1, hy.2.1⟩ z ⟨hz.1, hz.2.1⟩).1)
      (measure_mono_null inter_subset_right (volume_chart_faces R))
  have cover : Φ '' (O ∩ chartBox R) ⊆
      Φ '' (O ∩ chartInterior R) ∪ Φ '' (O ∩ (chartBox R \ chartInterior R)) := by
    rw [← image_union, ← inter_union_distrib_left, union_sdiff_self]
    exact image_mono (inter_subset_inter_right O subset_union_right)
  refine (lintegral_mono_set cover).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  rw [setLIntegral_measure_zero _ _ faces, add_zero]
  exact regular

/-! ### Energy on compact sets -/

/-- On a compact set without singular points all three terms of the energy are bounded. -/
theorem lintegral_compact_regular {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) {Y : Space 3 → Space 3}
    {U K : Set (Space 3)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hY : ContDiffOn ℝ 1 Y U) (hdet : ∀ y ∈ K, (jac Y y).det ≠ 0) :
    ∫⁻ z in K, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞ := by
  obtain ⟨M, m, hM, hm, bounds⟩ := exists_chart_bounds_of_isCompact hU hK hKU hY hdet
  have pointwise : ∀ z ∈ K, ENNReal.ofReal (singularDensity p s (jac Y z)) ≤
      ENNReal.ofReal (M ^ p + (M ^ 2) ^ p + m ^ (-s)) := by
    intro z hz
    obtain ⟨-, upper, lower⟩ := bounds z hz
    refine ENNReal.ofReal_le_ofReal (add_le_add (add_le_add ?_ ?_) ?_)
    · exact Real.rpow_le_rpow (norm_nonneg _) upper hp
    · exact Real.rpow_le_rpow (norm_nonneg _)
        ((norm_cof_le_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) upper 2)) hp
    · exact Real.rpow_le_rpow_of_nonpos hm lower (by linarith)
  refine (setLIntegral_mono' hK.measurableSet pointwise).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- If the energy is finite near the closed set `Z` and `Y` is regular off `Z`, then the
energy is finite on every compact set. -/
theorem lintegral_compact_singular {p s : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) {Y : Space 3 → Space 3}
    {Z T Q : Set (Space 3)} (hZ : IsClosed Z) (hT : T ∈ 𝓝ˢ Z)
    (near : ∫⁻ z in T, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞)
    (hY : ContDiffOn ℝ 1 Y Zᶜ) (hdet : ∀ x ∈ Zᶜ, 0 < (jac Y x).det) (hQ : IsCompact Q) :
    ∫⁻ z in Q, ENNReal.ofReal (singularDensity p s (jac Y z)) < ∞ := by
  obtain ⟨N, hN, hZN, hNT⟩ := mem_nhdsSet_iff_exists.1 hT
  have off : Q \ N ⊆ Zᶜ := fun _ hx hxZ => hx.2 (hZN hxZ)
  have far := lintegral_compact_regular hp hs hZ.isOpen_compl (hQ.diff hN) off hY
    fun y hy => (hdet y (off hy)).ne'
  have cover : Q ⊆ Q \ N ∪ T := fun x hx =>
    (em (x ∈ N)).elim (fun hxN => Or.inr (hNT hxN)) fun hxN => Or.inl ⟨hx, hxN⟩
  exact (lintegral_mono_set cover).trans_lt ((lintegral_union_le _ _ _).trans_lt
    (ENNReal.add_lt_top.2 ⟨far, near⟩))

/-- The upper bound in (W2) controls the energy by a constant times the sum of the
volume and the integral of the three singular terms. -/
theorem energy_of_singularDensity {p q s : ℝ} {W : Density 3} (hW : W1 W) (hg : W2 W p q s)
    {Q : Set (Space 3)} (hQ : volume Q < ∞) {y : Field 3}
    (hdet : ∀ᵐ x ∂volume.restrict Q, 0 < (y.grad x).det)
    (hE : ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (y.grad x)) < ∞) :
    energy Q W y < ∞ := by
  obtain ⟨c, C, -, hC, growth⟩ := hg
  have bound : energy Q W y ≤ ∫⁻ x in Q, ENNReal.ofReal C *
      (1 + ENNReal.ofReal (singularDensity p s (y.grad x))) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hdet] with x hx
    rw [← ENNReal.ofReal_toReal (hW.2.1 _ hx).ne, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (singularDensity_nonneg _ _ _), ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ((growth _ hx).2.trans_eq ?_)
    rw [singularDensity_of_det_pos p s hx]
    ring
  refine bound.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
    setLIntegral_const, one_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨hQ, hE⟩)

/-! ### The global statement -/

/-- Step 4 of Proposition 4.1 for an exponent 0 < b < 1 satisfying the two
integrability inequalities of the text. -/
theorem global_energy_of_exponent {p s b R : ℝ} (hp : 3 < p) (hs : 0 < s) (hb : 0 < b)
    (hb1 : b < 1) (hpb : p * (1 - b) < 1) (hsb : s * (2 * b - 1) < 1) (hR : R ∈ Ioc 0 1)
    {Φ Ψ Y : Space 3 → Space 3} {Z V : Set (Space 3)}
    (hc : Continuous Y) (hfix : ∃ (a : Space 3) (r : ℝ), ∀ x ∉ closedBall a r, Y x = x)
    (hYs : ContDiffOn ℝ 1 Y Zᶜ) (hYd : ∀ x ∈ Zᶜ, 0 < (jac Y x).det)
    (hext : ∃ (g : Space 3 → Space 3) (N : Set (Space 3)), IsOpen N ∧ Z ⊆ N ∧
      ContDiffOn ℝ 1 g N ∧ EqOn Y g Z)
    (hZ : Z = Φ '' {x ∈ chartBox R | x 0 = 0}) (hnear : Φ '' chartBox R ∈ 𝓝ˢ Z)
    (hlip : locallyBilipschitz Φ (chartBox R))
    (hΦ : ContDiffOn ℝ 1 Φ (interior (chartBox R)))
    (hV : IsOpen V) (hKV : sectorMap b '' chartBox R ⊆ V) (hΨ : ContDiffOn ℝ 1 Ψ V)
    (hdet : ∀ y ∈ sectorMap b '' chartBox R, (jac Ψ y).det ≠ 0)
    (hY : ∀ x ∈ chartBox R, Y (Φ x) = Ψ (sectorMap b x)) :
    volume Z = 0 ∧ globalField p (smoothField Y) ∧
      (∀ Q : Set (Space 3), IsCompact Q →
        ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (jac Y x)) < ∞) ∧
      ∀ (Q : Set (Space 3)) (W : Density 3) (q : ℝ), IsCompact Q → W1 W → W2 W p q s →
        energy Q W (smoothField Y) < ∞ := by
  have hp0 : 0 ≤ p := by linarith
  have slice_subset : chartSlice R ⊆ chartBox R := fun _ hx => hx.1
  have compactZ : IsCompact Z := by
    rw [hZ]
    exact (isCompact_chartSlice R).image_of_continuousOn (hlip.continuousOn.mono slice_subset)
  have nullZ : volume Z = 0 := by
    rw [hZ]
    exact volume_chart_image hlip (isCompact_chartSlice R) slice_subset (volume_chartSlice R)
  have interior_subset : chartInterior R ⊆ interior (chartBox R) :=
    interior_maximal (chartInterior_subset R) (isOpen_chartInterior R)
  have near := lintegral_chartBox_image hp0 hs.le hb hb1 hpb hsb hR.1 hR.2 hlip
    (hΦ.mono interior_subset) hV hKV hΨ hdet fun x hx => hY x (chartInterior_subset R hx)
  have finite (Q : Set (Space 3)) (hQ : IsCompact Q) :
      ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (jac Y x)) < ∞ :=
    lintegral_compact_singular hp0 hs.le compactZ.isClosed hnear near hYs hYd hQ
  have positive : ∀ᵐ x, 0 < (jac Y x).det := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nullZ] with x hx using hYd x hx
  have gradient (Q : Set (Space 3)) (hQ : IsCompact Q) :
      ∫⁻ x in Q, ENNReal.ofReal (‖jac Y x‖ ^ p) < ∞ := by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_).trans_lt (finite Q hQ)
    unfold singularDensity
    have h₁ : 0 ≤ ‖cof (jac Y x)‖ ^ p := by positivity
    have h₂ : 0 ≤ |(jac Y x).det| ^ (-s) := by positivity
    linarith
  exact ⟨nullZ, globalField_removable hp compactZ nullZ hc hYs hfix gradient positive hext,
    finite, fun Q W q hQ hW hg => energy_of_singularDensity hW hg hQ.measure_lt_top
      (ae_restrict_of_ae positive) (finite Q hQ)⟩

/-- **Step 4 of Proposition 4.1.** One exponent `b`, which depends only on `p` and `s`, serves
all source charts `Φ` on the parameter rectangle and all target charts `Ψ`. The singular set
`Z = Φ({ρ = 0})` is a null set, the classical derivative of `Y` off `Z` is its weak derivative
on the whole space, and the energy of `Y` is finite on every compact set. -/
theorem sector_global_energy {p s : ℝ} (hp : 3 < p) (hs : 0 < s) (hr : s < p / (p - 2)) :
    ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧ p * (1 - b) < 1 ∧ s * (2 * b - 1) < 1 ∧
      ∀ R ∈ Ioc (0 : ℝ) 1, ∀ (Φ Ψ Y : Space 3 → Space 3) (Z V : Set (Space 3)),
        Continuous Y → (∃ (a : Space 3) (r : ℝ), ∀ x ∉ closedBall a r, Y x = x) →
        ContDiffOn ℝ 1 Y Zᶜ → (∀ x ∈ Zᶜ, 0 < (jac Y x).det) →
        (∃ (g : Space 3 → Space 3) (N : Set (Space 3)), IsOpen N ∧ Z ⊆ N ∧
          ContDiffOn ℝ 1 g N ∧ EqOn Y g Z) →
        Z = Φ '' {x ∈ chartBox R | x 0 = 0} → Φ '' chartBox R ∈ 𝓝ˢ Z →
        locallyBilipschitz Φ (chartBox R) → ContDiffOn ℝ 1 Φ (interior (chartBox R)) →
        IsOpen V → sectorMap b '' chartBox R ⊆ V → ContDiffOn ℝ 1 Ψ V →
        (∀ y ∈ sectorMap b '' chartBox R, (jac Ψ y).det ≠ 0) →
        (∀ x ∈ chartBox R, Y (Φ x) = Ψ (sectorMap b x)) →
        volume Z = 0 ∧ globalField p (smoothField Y) ∧
          (∀ Q : Set (Space 3), IsCompact Q →
            ∫⁻ x in Q, ENNReal.ofReal (singularDensity p s (jac Y x)) < ∞) ∧
          ∀ (Q : Set (Space 3)) (W : Density 3) (q : ℝ), IsCompact Q → W1 W → W2 W p q s →
            energy Q W (smoothField Y) < ∞ := by
  obtain ⟨b, hhalf, hb1, hpb, hsb, -⟩ := sector_bilipschitz_chart_energy hp hs hr
  refine ⟨b, hhalf, hb1, hpb, hsb, ?_⟩
  intro R hR Φ Ψ Y Z V hc hfix hYs hYd hext hZ hnear hlip hΦ hV hKV hΨ hdet hY
  exact global_energy_of_exponent hp hs (by linarith) hb1 hpb hsb hR hc hfix hYs hYd hext hZ
    hnear hlip hΦ hV hKV hΨ hdet hY

end Elastic
