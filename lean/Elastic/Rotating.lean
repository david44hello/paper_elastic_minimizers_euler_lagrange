-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.SourceCoords
public import Elastic.TargetCoords

@[expose] public section

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace Elastic.Exterior
open SphereCoords Trefoil InsideOut
variable {b : ℝ} (E : Exterior b) (J : Interpolation)

def twist (q : ℂ × ℝ) : ℂ × ℝ := (E.P * (cis (q.2/6) * q.1),q.2)
def untwist (q : ℂ × ℝ) : ℂ × ℝ := (cis (-(q.2/6)) * (E.P⁻¹ * q.1),q.2)
def target (q : ℂ × ℝ) := E.rim J (E.twist q)
def turned (x : ℝ × ℝ) := (E.k x.1 : ℂ) * cis (-x.2)
def raw (p : (ℝ × ℝ) × ℝ) := E.source p.1.1 p.1.2 p.2
def mapped (p : (ℝ × ℝ) × ℝ) := E.target J (E.turned p.1,p.2)

theorem twist_norm (q : ℂ × ℝ) : ‖(E.twist q).1‖ = ‖q.1‖ := by
  simp only [twist,norm_mul,E.norm_P,norm_cis,one_mul]

theorem twist_coordinates (q : ℂ × ℝ) : CoordinatesAt E.twist q := by
  have hc := cis_smooth
  refine ⟨?_,E.untwist,?_,Eventually.of_forall fun p => ?_⟩
  · unfold twist; fun_prop
  · unfold untwist; fun_prop
  · have hn : E.P ≠ 0 := norm_ne_zero_iff.mp (E.norm_P.trans_ne one_ne_zero)
    simp only [untwist,twist,inv_mul_cancel_left₀ hn,cis,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

theorem target_coordinates {q : ℂ × ℝ} (h : ‖q.1‖ < E.R) : CoordinatesAt (E.target J) q :=
  (E.rim_coordinates J ((E.twist_norm q).trans_lt h)).comp (E.twist_coordinates q)

theorem target_mem {q : ℂ × ℝ} (h : ‖q.1‖ ≤ E.R) : E.target J q ∈ threeSphere :=
  E.rim_mem J ((E.twist_norm q).trans_le h)

theorem target_zero (t : ℝ) : E.target J (0,t) = (0,cis t) := by
  simp only [target,rim,twist,mul_zero,E.pack_at_zero J (norm_cis _)]

theorem k_pos {ρ : ℝ} (hρ : ρ ∈ Ioc 0 E.R) : 0 < E.k ρ := by
  rw [← E.radial.zero]
  exact E.radial.strictMonoOn ⟨le_rfl,E.R_pos.le⟩ ⟨hρ.1.le,hρ.2⟩ hρ.1

theorem k_lt {ρ : ℝ} (hρ : ρ ∈ Ioo 0 E.R) : E.k ρ < E.R := by
  have h := E.radial.strictMonoOn ⟨hρ.1.le,hρ.2.le⟩ ⟨E.R_pos.le,le_rfl⟩ hρ.2
  exact h.trans_eq E.radial.right

theorem norm_turned {x : ℝ × ℝ} (h : x.1 ∈ Icc 0 E.R) : ‖E.turned x‖ = E.k x.1 := by
  rw [turned,norm_mul,norm_cis,mul_one,Complex.norm_real,Real.norm_of_nonneg (E.radial.nonneg h)]

theorem turned_coordinates {x : ℝ × ℝ} (h : x.1 ∈ Ioo 0 E.R) : CoordinatesAt E.turned x := by
  obtain ⟨hc,hd⟩ := E.deriv_pos _ h.1
  have hp := E.k_pos ⟨h.1,h.2.le⟩
  have he := E.norm_turned (x := x) ⟨h.1.le,h.2.le⟩
  have hn := norm_pos_iff.mp (hp.trans_eq he.symm)
  obtain ⟨g,hg,he'⟩ := smooth_scalar_inverse hc (hc.differentiableAt (by simp)).hasDerivAt hd.ne'
  obtain ⟨u,hu,hu'⟩ := cis_inverse (-x.2)
  have hr (x : ℝ × ℝ) (hx : 0 < E.k x.1) : dir (E.turned x) = cis (-x.2) :=
    (dir_mul hx _).trans (dir_of_unit (norm_cis _))
  rw [← hr x hp] at hu
  rw [← he] at hg
  refine ⟨(Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hc.comp _ contDiffAt_fst)).mul
    (cis_smooth.contDiffAt.comp _ contDiffAt_snd.neg),fun z => (g ‖z‖,-u (dir z)),
    (hg.comp _ (contDiffAt_id.norm ℝ hn)).prodMk (hu.comp _ (dir_smooth hn)).neg,?_⟩
  filter_upwards [(continuous_fst.tendsto x).eventually he',
    (continuous_snd.neg.tendsto x).eventually hu',
    (continuous_fst.tendsto x).eventually (isOpen_Ioo.eventually_mem h)] with y hy hy' hy''
  change u (cis (-y.2)) = -y.2 at hy'
  simp only [E.norm_turned (x := y) ⟨hy''.1.le,hy''.2.le⟩,
    hr y (E.k_pos ⟨hy''.1,hy''.2.le⟩),hy,hy',neg_neg]

theorem raw_coordinates {p : (ℝ × ℝ) × ℝ} (hp : p.1.1 ∈ Ioc 0 E.R) :
    CoordinatesAt E.raw p := by
  obtain ⟨L,hL⟩ := E.lip
  have hlt := hp.2.trans_lt E.R_lt
  obtain ⟨D,hD⟩ := E.profile.exists_equiv_fderiv hL E.smooth (x := p.1) ⟨hp.1,hlt⟩
  have h := CoordinatesAt.of_equiv (IsProfile.contDiffAt_polarMap E.smooth hp.1) hD
  have hz := E.profile.polarMap_mem E.cut.pos E.small ⟨hp.1.le,hp.2⟩ p.1.2
  have h₀ := E.A.G_notMem ((E.A.mem_cell _).mpr hz.2) (E.cut.ne_zero hz)
  exact CoordinatesAt.comp (f := Prod.map (polarMap E.r) (@id ℝ)) (x := p)
    (E.A.plate_coordinates h₀ p.2) (h.prod_id p.2)

theorem mapped_coordinates {p : (ℝ × ℝ) × ℝ} (hp : p.1.1 ∈ Ioo 0 E.R) :
    CoordinatesAt (E.mapped J) p := by
  have he := (E.norm_turned (x := p.1) ⟨hp.1.le,hp.2.le⟩).trans_lt (E.k_lt hp)
  exact CoordinatesAt.comp (f := Prod.map E.turned (@id ℝ)) (x := p)
    (E.target_coordinates J (q := (E.turned p.1,p.2)) he)
    ((E.turned_coordinates (x := p.1) hp).prod_id p.2)

theorem collapse_source {ρ : ℝ} (hρ : ρ ∈ Icc 0 E.R) (θ t : ℝ) :
    E.collapse J (E.source ρ θ t) = E.target J (E.turned (ρ,θ),t) := by
  let x : region (Ici E.ε) := ⟨_,E.source_mem hρ θ t⟩
  have hd : E.disk x = (E.twist (E.turned (ρ,θ),t)).1 := by
    rw [disk,show (E.Y x).1.val = _ from (E.Y_source hρ θ t).1]; rfl
  have hw : E.circle x = cis t := congrArg Subtype.val (E.Y_source hρ θ t).2
  change E.collapse J x = _
  rw [E.at_exterior J x,outside,hd,hw]
  rfl

end Elastic.Exterior
