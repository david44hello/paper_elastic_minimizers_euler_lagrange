-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Construction
public import Elastic.Morrey

@[expose] public section
noncomputable section
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- Exterior and boundary fibres in Lemma 5.2(ii). The field F agrees with
the reference map off U, where the latter has just one preimage per target. -/
theorem exterior_fibres {U V : Set (Space 3)} {F G g : Space 3 → Space 3}
    (ho : IsOpen V) (hUV : U = G ⁻¹' V) (hi : InjOn G Uᶜ)
    (hinv : ∀ z, G (g z) = z) (he : EqOn F G Uᶜ) (hm : MapsTo F U (closure V)) :
    (∀ z ∉ closure V, F ⁻¹' {z} = {g z}) ∧
      ∀ z ∈ frontier V, F ⁻¹' {z} ⊆ U ∪ {g z} := by
  have hout (z : Space 3) (hz : z ∉ V) : g z ∈ Uᶜ := by
    rw [hUV,mem_compl_iff,mem_preimage,hinv]
    exact hz
  have huniq (z : Space 3) (hz : z ∉ V) (x : Space 3) (hx : x ∉ U) (heq : F x = z) :
      x = g z := hi hx (hout z hz) ((he hx).symm.trans (heq.trans (hinv z).symm))
  constructor
  · intro z hz
    have hn : z ∉ V := fun h => hz (subset_closure h)
    ext x
    change F x = z ↔ x = g z
    constructor
    · intro h
      exact huniq z hn x (fun hU => hz (h ▸ hm hU)) h
    · rintro rfl
      exact (he (hout z hn)).trans (hinv z)
  intro z hz x hx
  rw [ho.frontier_eq] at hz
  exact or_iff_not_imp_left.mpr fun h => huniq z hz.2 x h hx

/-- Lemma 6.1 in the target ball, with all short continua tested
against one compact set and one threshold. -/
def shortContinuum (U : Set (Space 3)) (R : ℝ) (F : Space 3 → Space 3) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K ⊆ U, IsCompact K ∧ ∃ c ∈ Ioo (0 : ℝ) δ,
    ∀ S ⊆ ball (0 : Space 3) R, IsCompact S → IsConnected S → diam S ≤ 2*c →
      (μH[1] : Measure (Space 3)) (K ∩ F ⁻¹' S) < ENNReal.ofReal c → diam (F ⁻¹' S) < δ

theorem lemma_6_1 {U : Set (Space 3)} {R : ℝ} {F : Space 3 → Space 3} (ho : IsOpen U)
    (hc : Continuous F) (hi : InjOn F Uᶜ) (hfix : ∀ x ∉ closedBall (0 : Space 3) R, F x = x)
    (hconn : ∀ S, IsCompact S → IsConnected S → IsConnected (F ⁻¹' S)) :
    shortContinuum U R F := by
  intro δ hδ
  obtain ⟨K,hK,hcK,c,hc₀,hcδ,h⟩ := short_preimages (isCompact_closedBall 0 R) ho hc
    (hi.mono (show closedBall (0 : Space 3) R \ U ⊆ Uᶜ from fun _ hx => hx.2)) hδ
  refine ⟨K,hK,hcK,c,⟨hc₀,by linarith⟩,?_⟩
  intro S hsub hS hcon
  refine h S hS ?_ (hconn _ hS hcon)
  intro x hx
  by_contra hn
  exact hn (by rw [← hfix x hn]; exact ball_subset_closedBall (hsub hx))

/-- Lemmas 5.1, 5.2, 6.1 and Proposition 6.3 for one family. The energy and
Hölder bounds are uniform over all gaps. The lower length bound concerns
only the part of each small circle inside the chosen horizontal disc. -/
theorem family_estimates (pal : Published.palais) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    {p q s : ℝ} (hp : 3 < p) (hq : 1 < q) (hs : 0 < s) (hs' : s < p/(p-2))
    {W : Density 3} (hw : W1 W) (hg : W2 W p q s) :
    ∃ b : ℝ, ∃ M : Model b, ∃ R : ℝ, 0 < R ∧ globalField p (smoothField M.Y) ∧
      (∀ x ∉ ball 0 R, M.Y x = x) ∧ energy (ball 0 R) W (smoothField M.Y) < ∞ ∧
      ∃ (domains targets : Ioo (0 : ℝ) 1 → Set (Space 3))
        (data : Ioo (0 : ℝ) 1 → Space 3 → Space 3),
      ∀ E : ℝ≥0∞, E < ∞ → ∃ L ε : ℝ, 0 < L ∧ 0 < ε ∧
      ∀ e : Ioo (0 : ℝ) 1,
        let U := domains e
        let V := targets e
        let h := data e
        body U h ∧ ballLike V ∧ U ⊆ ball 0 R ∧
        cuts V e ∧ U = M.Y ⁻¹' V ∧ EqOn M.Y h (frontier U) ∧ h '' closure U = closure V ∧
        admissible U h W (smoothField M.Y) ∧
        energy U W (smoothField M.Y) ≤ energy (ball 0 R) W (smoothField M.Y) ∧
        ∀ y, admissible U h W y → energy U W y ≤ E →
        let Y := paste U y (smoothField M.Y)
        globalField p Y ∧ (∀ x ∉ ball 0 R, Y.val x = x) ∧ MapsTo Y.val U (closure V) ∧
        (∀ x ∈ closedBall (0 : Space 3) R, ∀ w ∈ closedBall (0 : Space 3) R,
          dist (Y.val x) (Y.val w) ≤ L * dist x w ^ (1-3/p)) ∧
        (∀ z ∉ closure V, Y.val ⁻¹' {z} = {M.g z}) ∧
        (∀ z ∈ frontier V, Y.val ⁻¹' {z} ⊆ U ∪ {M.g z}) ∧
        shortContinuum U R Y.val ∧
        ((e : ℝ) < ε → (¬ InjOn y.val (closure U)) ∧ discPinch U Y.val) := by
  obtain ⟨b,M,_,_,h₀,_,_,_,hinv,hgc,hloop,_,henergy⟩ := reference_map pal hp hs hs'
  obtain ⟨r,hr,hfix,hd,hgQ,hU⟩ := M.common_ball
  let R := r+1
  let Q := closedBall (0 : Space 3) R
  have hR : 0 < R := hr.trans (lt_add_one r)
  have hsub : closedBall (0 : Space 3) r ⊆ ball 0 R := closedBall_subset_ball (lt_add_one _)
  have hsub' : closedBall (0 : Space 3) r ⊆ Q := hsub.trans ball_subset_closedBall
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hfix₀ : ∀ x ∉ ball (0 : Space 3) R, M.Y x = x :=
    fun x hx => hfix x fun hh => hx (hsub hh)
  have hfix' : ∀ x ∉ Q, M.Y x = x :=
    fun x hx => hfix x fun hh => hx (hsub' hh)
  have hd' : discsInside Q := fun t r h v hv => hsub' (hd t r h v hv)
  have hgQ' : MapsTo M.g coreCircle Q := fun _ hx => hsub' (hgQ hx)
  have hfin : energy (ball 0 R) W (smoothField M.Y) < ∞ :=
    (lintegral_mono_set ball_subset_closedBall).trans_lt (henergy Q W q hQ hw hg)
  choose chart data hdata using (fun e : Ioo (0 : ℝ) 1 => M.bodies pal e.2)
  refine ⟨b,M,R,hR,h₀,hfix₀,hfin,fun e => M.domain (DentChart.place ∘ chart e),
    fun e => leftover M.T.D (DentChart.place ∘ chart e),data,?_⟩
  intro E hE
  obtain ⟨B,hB,hbound⟩ := uniform_growth hg hw (show volume Q < ∞ from hQ.measure_lt_top) hE
  have hm := ENNReal.add_lt_top.mpr ⟨hB,h₀.2.2.2.1 Q hQ⟩
  obtain ⟨L,hL,hholder⟩ := Cone.morrey p hp R hR _ hm
  obtain ⟨κ,hκ,hmod⟩ := Cone.morrey.modulus p hp R hR _ hm (3/20) (by norm_num)
  obtain ⟨ε,hε,hpinch⟩ := uniform_pinch hq hs hw hg hQ hd' hE hκ hinv hgQ' hgc hloop
  refine ⟨L,ε,hL,hε,?_⟩
  intro e
  let c := chart e
  let h := data e
  obtain ⟨hc,hb,hv,hcut,hpre,htrace,hi,him⟩ := hdata e
  let U := M.domain (DentChart.place ∘ c)
  let V := leftover M.T.D (DentChart.place ∘ c)
  have hu : U ⊆ ball 0 R := (hU _ _ hc).trans hsub
  have hu' : U ⊆ Q := hu.trans ball_subset_closedBall
  have he0 : energy U W (smoothField M.Y) ≤ energy (ball 0 R) W (smoothField M.Y) :=
    lintegral_mono_set hu
  have hsob := globalField.sobolev_bounded hp h₀ hb.2.1
  refine ⟨hb,hv,hu,hcut,hpre,htrace,him,
    ⟨M.continuous.continuousOn,htrace,hsob,he0.trans_lt hfin⟩,he0,?_⟩
  intro y hy hle
  let Y := paste U y (smoothField M.Y)
  have hbnd : gradientEnergy U p y ≤ B := hbound U h y (measure_mono hu') hy hle
    (fun A => ‖A‖ ^ p) (fun A _ =>
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hY : globalField p Y :=
    global_paste hp gradient_pasting h₀ hsob hb htrace hw hy (hbnd.trans_lt hB)
  have hyid : ∀ x ∉ Q, Y.val x = x := paste_fixed hu' hfix'
  have htotal : gradientEnergy Q p Y ≤ B + gradientEnergy Q p (smoothField M.Y) :=
    (paste_gradientEnergy hb.1 hu').trans (add_le_add hbnd le_rfl)
  obtain ⟨hvol,hloc⟩ := degree p hp Y hY Q hQ hyid
  have hout := paste_outside U y (smoothField M.Y)
  have hvol₀ := (degree p hp _ h₀ Q hQ hfix').1
  have hj := hY.jacMeas
  have hpos := hY.2.2.2.2
  have himg := extension_image hb.1 hpre hY.1 h₀.1 hout hvol hvol₀ hj hpos
  obtain ⟨hext,hbd⟩ := exterior_fibres hv.1 hpre hi M.Y_g hout.1 himg
  have hconn := extension_connected hY.1 hQ hyid hvol hj hpos hloc
  refine ⟨hY,paste_fixed hu hfix₀,himg,hholder Y hY htotal,hext,hbd,
    lemma_6_1 hb.1 hY.1 (paste_inj_exterior hi) hyid hconn,?_⟩
  intro hsml
  have hresult := hpinch e e.2.1 hsml U V h y Y hb.1 hu' hcut hpre hy hle
    (paste_inside U y (smoothField M.Y)) hY.1 hvol hout.1 (paste_inj_exterior hi) himg hyid
    (hmod Y hY htotal) hconn (cylinder_coarea coarea hp hw hg hb.1 hb.2.1.measure_lt_top hy)
  exact ⟨hresult.2.1.1,hresult.2.2⟩

/-- Along a single family, the energy of admissible homeomorphisms goes
to infinity as the angular half-width tends to zero. The reference competitors
have uniformly bounded energy throughout that same family. -/
theorem homeomorphism_energy (pal : Published.palais) (degree : Published.degreeSpace)
    (coarea : Published.coareaSpace)
    {p q s : ℝ} (hp : 3 < p) (hq : 1 < q) (hs : 0 < s) (hs' : s < p/(p-2))
    {W : Density 3} (hw : W1 W) (hg : W2 W p q s) :
    ∃ (U V : Ioo (0 : ℝ) 1 → Set (Space 3)) (h : Ioo (0 : ℝ) 1 → Space 3 → Space 3)
      (Y : Field 3) (C : ℝ≥0∞), C < ∞ ∧
      (∀ e, body (U e) (h e) ∧ ballLike (V e) ∧ cuts (V e) e ∧ U e = Y.val ⁻¹' V e ∧
        admissible (U e) (h e) W Y ∧ energy (U e) W Y ≤ C) ∧
      ∀ E : ℝ≥0∞, E < ∞ → ∃ ε : ℝ, 0 < ε ∧ ∀ e : Ioo (0 : ℝ) 1, (e : ℝ) < ε →
        ∀ y, admissible (U e) (h e) W y → InjOn y.val (closure (U e)) → E < energy (U e) W y := by
  obtain ⟨b,M,R,_,_,_,hC,U,V,h,hall⟩ := family_estimates pal degree coarea hp hq hs hs' hw hg
  refine ⟨U,V,h,smoothField M.Y,_,hC,?_,?_⟩
  · intro e
    obtain ⟨_,_,_,_,h0⟩ := hall 0 ENNReal.zero_lt_top
    obtain ⟨hb,hv,_,hc,hu,_,_,ha,he,_⟩ := h0 e
    exact ⟨hb,hv,hc,hu,ha,he⟩
  · intro E hE
    obtain ⟨_,ε,_,hε,hsml⟩ := hall E hE
    refine ⟨ε,hε,?_⟩
    intro e he y hy hi
    by_contra! hle
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := hsml e
    obtain ⟨_,_,_,_,_,_,_,hpin⟩ := h y hy hle
    exact (hpin he).1 hi

end Elastic
