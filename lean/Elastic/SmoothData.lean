-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.PlaneDatum
public import Elastic.Inputs.Published

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

theorem smooth_cutoff {n : ℕ} {K V : Set (Space n)} (hK : IsCompact K) (hV : IsOpen V)
    (hsub : K ⊆ V) {h : Space n → Space n} (hh : ContDiffOn ℝ 1 h V) :
    ∃ g : Space n → Space n, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] h := by
  obtain ⟨ε,hε,hv⟩ := hK.exists_cthickening_subset_open hV hsub
  have hcl : IsCompact (cthickening ε K) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hK.isBounded.cthickening⟩
  have hsmall : cthickening (ε/2) K ⊆ thickening ε K :=
    cthickening_subset_thickening' hε (half_lt_self hε) _
  obtain ⟨η,hη,_,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening hsmall
  have ht : tsupport η ⊆ cthickening ε K := by
    rw [tsupport,hs]
    exact closure_thickening_subset_cthickening _ _
  have hηc : HasCompactSupport η := hcl.of_isClosed_subset (isClosed_tsupport η) ht
  refine ⟨η • h, contDiff_iff_contDiffAt.mpr ?_, hηc.smul_right, ?_⟩
  · intro x
    by_cases hx : x ∈ V
    · exact hη.contDiffAt.smul (hh.contDiffAt (hV.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : Space n))).congr_of_eventuallyEq ?_
      have hxo : x ∈ (tsupport η)ᶜ := fun hmem => hx (hv (ht hmem))
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hxo] with u hu
      change η u • h u = 0
      rw [image_eq_zero_of_notMem_tsupport (show u ∉ tsupport η from hu), zero_smul]
  · intro x hx
    have hnh := isOpen_thickening.mem_nhds (self_subset_thickening (half_pos hε) K hx)
    filter_upwards [hnh] with u hu
    change η u • h u = h u
    rw [(h1 u).mp (thickening_subset_cthickening _ _ hu), one_smul]

private theorem memLp_on_bounded {E : Type} [NormedAddCommGroup E]
    {f : Space 3 → E} (hf : Continuous f) {U : Set (Space 3)} (hU : Bornology.IsBounded U) :
    MemLp f (.ofReal 1) (volume.restrict U) := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  exact (hf.continuousOn.integrableOn_compact hU.isCompact_closure).mono_set subset_closure

theorem smooth_energy {U : Set (Space 3)} (hU : Bornology.IsBounded U)
    {g : Space 3 → Space 3} (hg : ContDiff ℝ 1 g) {W : Density 3} (hw : W1 W)
    (hd : ∀ x ∈ closure U, 0 < (jac g x).det) : energy U W (smoothField g) < ∞ := by
  have hc : ContinuousOn (fun x => (W (jac g x)).toReal) (closure U) :=
    hw.2.2.1.continuousOn.comp (continuous_jac hg).continuousOn hd
  have hi := (hc.integrableOn_compact (μ := volume) hU.isCompact_closure).hasFiniteIntegral
  refine lt_of_le_of_lt ?_ ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hi)
  refine (lintegral_mono_set subset_closure).trans ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with x hx
  exact (ENNReal.ofReal_toReal (hw.2.1 _ (hd x hx)).ne).symm.le

theorem smooth_competitor {U : Set (Space 3)} {h : Space 3 → Space 3}
    (hb : body U h) {W : Density 3} (hw : W1 W) :
    ∃ y, admissible U h W y ∧ ∃ L, LipschitzOnWith L y.val U := by
  obtain ⟨_,_,⟨V,hV,hsub,hc⟩,_⟩ := hb.2.2.2.1
  have hu := hb.2.1
  obtain ⟨g,hg,hgc,he⟩ := smooth_cutoff hu.isCompact_closure hV hsub (hc.of_le (by simp))
  obtain ⟨L,hL⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  refine ⟨smoothField g, ⟨hg.continuous.continuousOn,
    fun x hx => (he x hx.1).eq_of_nhds, ⟨memLp_on_bounded hg.continuous hu,
      memLp_on_bounded (continuous_jac hg) hu, weakGradient_smoothField U hg⟩,
    smooth_energy hu hg hw ?_⟩, L, hL.lipschitzOnWith⟩
  intro x hx
  have hj : jac g x = jac h x := by unfold jac; rw [(he x hx).fderiv_eq]
  rw [hj]
  exact hb.2.2.2.2 x hx

end Elastic
