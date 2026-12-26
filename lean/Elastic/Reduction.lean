-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Consequences
public import Elastic.SmoothData

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace Elastic

open scoped Matrix.Norms.Frobenius

/-- The coercivity estimate needed by the three-dimensional existence theorem. -/
def ballBound (W : Density 3) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ A : Mat 3, 0 < A.det →
    c * (‖A‖ ^ 2 + ‖cof A‖ ^ (3/2 : ℝ)) - C ≤ (W A).toReal

/-- The body and comparison map that control the common energy sublevel. -/
def bodyGoal (W : Density 3) : Prop :=
  ∃ U h, body U h ∧ nonRound U ∧ ∃ w, admissible U h W w ∧
    ∀ y, admissible U h W y → energy U W y ≤ energy U W w + 1 →
      regularCircles U y ∧ pinch U y

variable {W : Density 3} {p q s : ℝ}

theorem select_body (ball : Published.ballSpace) (hp : 3 < p) (hw : W1 W)
    (hg : W2 W p q s) (hbound : ballBound W) (hbody : bodyGoal W) :
    ∃ U h, body U h ∧ nonRound U ∧ attained U h W ∧ sublevelPinch U h W := by
  obtain ⟨U,h,hb,hn,w,hw',hpinch⟩ := hbody
  obtain ⟨c,C,hc,hcc⟩ := coercive_bound hg
  refine ⟨U,h,hb,hn,ball W hw hbound ⟨p,c,C,hp,hc,hcc⟩ U h hb ⟨w,hw'⟩, ?_⟩
  intro y hy he
  have hmin : minimum U h W ≤ energy U W w := iInf₂_le w hw'
  exact hpinch y hy (he.trans (add_le_add_left hmin _))

/-- Reduction of Theorem 1.1. The geometric and coercivity premises
are obligations of this proof. -/
theorem main_reduction (ball : Published.ballSpace) (hp : 3 < p)
    (hq : 2 < q) (hs : 1/(q-2) ≤ s) (hw : W1 W) (hg : W2 W p q s) (hder : W3 W s)
    (hbound : ballBound W) (hbody : bodyGoal W) : mainStatement W := by
  obtain ⟨U,h,hb,hn,hat,hpinch⟩ := select_body ball hp hw hg hbound hbody
  exact ⟨U,h,hb,hn,hat,near_min_of_pinch hb hpinch hq hs hw hg hder⟩

/-- Reduction of Theorem 1.2 with common witnesses on the overlap.
The pinch property has no dependence on a particular choice of q. -/
theorem lavrentiev_reduction (ball : Published.ballSpace) (hp : 3 < p)
    (hs : 1 ≤ s) (hw : W1 W) (hg : W2 W p q s)
    (hbound : ballBound W) (hbody : bodyGoal W) : lavrentievStatement W s := by
  obtain ⟨U,h,hb,hn,hat,hpinch⟩ := select_body ball hp hw hg hbound hbody
  refine ⟨U,h,hb,hn,hat,gap_of_pinch hb hpinch hs hw hg (smooth_competitor hb hw), ?_⟩
  rintro ⟨q',hq',hs',p',_,_,_,hg',hder⟩
  exact near_min_of_pinch hb hpinch hq' hs' hw hg' hder

end Elastic
