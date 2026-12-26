-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Family
public import Elastic.Nonround

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

/-- Deduce the uniform low-energy obstruction from a reference family.
This reduction does not assert that such a family exists. -/
theorem family_to_body (degree : Published.degreeSpace) (morrey : uniformModulus)
    (coarea : Published.coareaSpace) (glue : pastingIdentity)
    {p q s : ℝ} (hp : 3 < p) (hq : 1 < q) (hs : 0 < s)
    {W : Density 3} (hw : W1 W) (hg : W2 W p q s) (hfamily : referenceFamily p W) :
    bodyGoal W := by
  obtain ⟨Y₀,g,R,hR,h₀,hfix,hE,hd,hinv,hgQ,hgc,hloop,hchoose⟩ := hfamily
  let Q := closedBall (0 : Space 3) R
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQvol : volume Q < ∞ := hQ.measure_lt_top
  have hE' : energy Q W Y₀ + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨hE,ENNReal.one_lt_top⟩
  obtain ⟨B,hB,hbound⟩ := uniform_growth hg hw hQvol hE'
  have hm : B + gradientEnergy Q p Y₀ < ∞ := ENNReal.add_lt_top.mpr ⟨hB,h₀.2.2.2.1 Q hQ⟩
  obtain ⟨κ,hκ,hmod⟩ := morrey p hp R hR _ hm (3/20) (by norm_num)
  obtain ⟨ε,hε,hpinch⟩ := uniform_pinch hq hs hw hg hQ hd hE' hκ hinv hgQ hgc hloop
  obtain ⟨ε',hε',hnr⟩ := not_round h₀.1 hgc hinv R
  obtain ⟨e,U,V,h,he,hle,hb,hU,hcuts,hpre,htrace,hi,hsob⟩ :=
    hchoose (min ε ε') (lt_min hε hε')
  obtain ⟨he',he''⟩ := lt_min_iff.mp hle
  have hcomp : energy U W Y₀ ≤ energy Q W Y₀ := lintegral_mono_set hU
  have ha : admissible U h W Y₀ :=
    ⟨h₀.1.continuousOn,htrace,hsob,hcomp.trans_lt hE⟩
  refine ⟨U,h,hb,hnr e he he'' U V hcuts hpre hU,Y₀,ha,?_⟩
  intro y hy hle
  have henergy : energy U W y ≤ energy Q W Y₀ + 1 := hle.trans (by gcongr)
  have hbnd : gradientEnergy U p y ≤ B := hbound U h y (measure_mono hU) hy henergy
    (fun A => ‖A‖ ^ p) (fun A hdet =>
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  let Y := paste U y Y₀
  have hY : globalField p Y :=
    global_paste hp glue h₀ hsob hb htrace hw hy (hbnd.trans_lt hB)
  have hfix' : ∀ x ∉ Q, Y.val x = x := paste_fixed hU hfix
  have htotal : gradientEnergy Q p Y ≤ B + gradientEnergy Q p Y₀ :=
    (paste_gradientEnergy hb.1 hU).trans (add_le_add hbnd le_rfl)
  obtain ⟨hvol,hloc⟩ := degree p hp Y hY Q hQ hfix'
  have hout := paste_outside U y Y₀
  have hvol₀ := (degree p hp Y₀ h₀ Q hQ hfix).1
  have hj := hY.jacMeas
  have hpos := hY.2.2.2.2
  have himg := extension_image hb.1 hpre hY.1 h₀.1 hout hvol hvol₀ hj hpos
  have hconn := extension_connected hY.1 hQ hfix' hvol hj hpos hloc
  have hresult := hpinch e he he' U V h y Y hb.1 hU hcuts hpre hy henergy (paste_inside U y Y₀)
    hY.1 hvol hout.1 (paste_inj_exterior hi) himg hfix' (hmod _ hY htotal) hconn
    (cylinder_coarea coarea hp hw hg hb.1 hb.2.1.measure_lt_top hy)
  exact ⟨hresult.1,hresult.2.1⟩

/-- The remaining construction is uniform over the two exponent regimes. -/
def construction : Prop :=
  ∀ p q s : ℝ, 3 < p → 1 < q → q ≤ p → 0 < s → s < p / (p-2) →
    ∀ W, W1 W → W2 W p q s → referenceFamily p W

/-- Both three-dimensional theorems conditional on the reference family
and the gluing identity, with the named outside results made explicit. -/
theorem reduction_to_construction (ball : Published.ballSpace) (degree : Published.degreeSpace)
    (morrey : uniformModulus) (coarea : Published.coareaSpace)
    (glue : pastingIdentity) (make : construction) : mainTarget ∧ lavrentievTarget := by
  constructor
  · intro p q s hp hq hqp hs hs' W hw hg hder
    have hq' : 0 < q-2 := by linarith
    have hq1 : 1 < q := by linarith
    have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
    have hbody := family_to_body degree morrey coarea glue hp hq1 hs0 hw hg
      (make p q s hp hq1 hqp hs0 hs' W hw hg)
    exact main_reduction ball hp hq hs hw hg hder (ball_growth hp hg) hbody
  · intro p q s hp hq hqp hs hs' W hw hg
    have hs0 : 0 < s := by linarith
    have hbody := family_to_body degree morrey coarea glue hp hq hs0 hw hg
      (make p q s hp hq hqp hs0 hs' W hw hg)
    exact lavrentiev_reduction ball hp hs hw hg (ball_growth hp hg) hbody

end Elastic
