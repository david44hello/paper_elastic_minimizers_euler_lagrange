-- Copyright (C) Dave Goel 2026. Licensed under the Apache License, Version 2.0.
module
public import Elastic.Definitions

/-! Hexagonal lattices in the complex plane: generation by a shortest vector
and its rotated image, and the Voronoi cell. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology Matrix.Norms.Frobenius
namespace Elastic

/-- The multiplier of the rotation through the angle `-π/3`. -/
def hexRoot : ℂ := Complex.exp (-(Real.pi / 3) * Complex.I)

/-- `a` is a shortest nonzero element of `Λ`. -/
def IsShortest (Λ : AddSubgroup ℂ) (a : ℂ) : Prop :=
  a ∈ Λ ∧ a ≠ 0 ∧ ∀ z ∈ Λ, z ≠ 0 → ‖a‖ ≤ ‖z‖

theorem hexRoot_eq_exp_ofReal :
    hexRoot = Complex.exp (((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I) := by
  unfold hexRoot
  push_cast
  rfl

theorem hexRoot_re : hexRoot.re = 1 / 2 := by
  rw [hexRoot_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    Real.cos_pi_div_three]

theorem hexRoot_im : hexRoot.im = -(√3 / 2) := by
  rw [hexRoot_eq_exp_ofReal, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
    Real.sin_pi_div_three]

theorem norm_hexRoot : ‖hexRoot‖ = 1 := by
  rw [hexRoot_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]

theorem sqrt_three_mul_self : √3 * √3 = (3 : ℝ) :=
  Real.mul_self_sqrt (by norm_num)

/-- `w ^ 2 = w - 1` for `w = exp (-iπ/3)`. -/
theorem hexRoot_sq : hexRoot ^ 2 = hexRoot - 1 := by
  have h3 := sqrt_three_mul_self
  apply Complex.ext
  · rw [pow_two, Complex.mul_re, Complex.sub_re, Complex.one_re, hexRoot_re, hexRoot_im]
    linear_combination (-1 / 4) * h3
  · rw [pow_two, Complex.mul_im, Complex.sub_im, Complex.one_im, hexRoot_re, hexRoot_im]
    ring

theorem comb_re (x y : ℝ) : ((x : ℂ) + y * hexRoot).re = x + y / 2 := by
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, hexRoot_re]
  ring

theorem comb_im (x y : ℝ) : ((x : ℂ) + y * hexRoot).im = -(y * √3 / 2) := by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, hexRoot_im]
  ring

/-- The norm form of the basis `1, w`. -/
theorem normSq_comb (x y : ℝ) :
    Complex.normSq ((x : ℂ) + y * hexRoot) = x ^ 2 + x * y + y ^ 2 := by
  rw [Complex.normSq_apply, comb_re, comb_im]
  linear_combination (y ^ 2 / 4) * sqrt_three_mul_self

/-- `1, w` span the plane over the reals. -/
theorem exists_comb (z : ℂ) : ∃ x y : ℝ, z = (x : ℂ) + y * hexRoot := by
  have h0 : √3 ≠ 0 := by positivity
  refine ⟨z.re + z.im / √3, -(2 * z.im / √3), Complex.ext ?_ ?_⟩
  · rw [comb_re]; ring
  · rw [comb_im]; field_simp

/-- `1, w` are independent over the reals. -/
theorem comb_inj {x y x' y' : ℝ}
    (h : (x : ℂ) + y * hexRoot = (x' : ℂ) + y' * hexRoot) : x = x' ∧ y = y' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [comb_re, comb_re] at hre
  rw [comb_im, comb_im] at him
  have h0 : 0 < √3 := by positivity
  have hy : y = y' := by
    apply mul_right_cancel₀ h0.ne'
    linarith
  exact ⟨by rw [hy] at hre; linarith, hy⟩

/-- The rounding error in the norm form is at most `3/4`. -/
theorem form_le_of_abs_le_half {s t : ℝ} (hs : |s| ≤ 1 / 2) (ht : |t| ≤ 1 / 2) :
    s ^ 2 + s * t + t ^ 2 ≤ 3 / 4 := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (by linarith : (0 : ℝ) ≤ s + 1 / 2),
    mul_nonneg (sub_nonneg.mpr ht2) (by linarith : (0 : ℝ) ≤ t + 1 / 2),
    sq_nonneg (s - t)]

/-- Every element of a rotation-invariant subgroup is an integer combination
of a shortest vector `a` and its image `w * a`. -/
theorem IsShortest.exists_int_comb {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) {z : ℂ} (hz : z ∈ Λ) :
    ∃ m n : ℤ, z = m • a + n • (hexRoot * a) := by
  obtain ⟨haΛ, ha0, hmin⟩ := ha
  obtain ⟨x, y, hxy⟩ := exists_comb (z / a)
  have hzxy : z = ((x : ℂ) + y * hexRoot) * a := by
    rw [← hxy, div_mul_cancel₀ z ha0]
  refine ⟨round x, round y, ?_⟩
  by_contra hne
  have hrΛ : z - (round x • a + round y • (hexRoot * a)) ∈ Λ :=
    Λ.sub_mem hz (Λ.add_mem (Λ.zsmul_mem haΛ _) (Λ.zsmul_mem (hR a haΛ) _))
  have hr : z - (round x • a + round y • (hexRoot * a)) =
      (((x - round x : ℝ) : ℂ) + ((y - round y : ℝ) : ℂ) * hexRoot) * a := by
    rw [hzxy, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have hle := hmin _ hrΛ (sub_ne_zero.mpr hne)
  have hsq : Complex.normSq a ≤
      Complex.normSq (z - (round x • a + round y • (hexRoot * a))) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg a) hle 2
  rw [hr, Complex.normSq_mul, normSq_comb] at hsq
  have hform := form_le_of_abs_le_half (abs_sub_round x) (abs_sub_round y)
  have hpos : 0 < Complex.normSq a := Complex.normSq_pos.mpr ha0
  nlinarith [mul_le_mul_of_nonneg_right hform hpos.le]

/-- The integer coordinates with respect to `a, w * a` are unique. -/
theorem int_comb_inj {a : ℂ} (ha0 : a ≠ 0) {m n m' n' : ℤ}
    (h : m • a + n • (hexRoot * a) = m' • a + n' • (hexRoot * a)) : m = m' ∧ n = n' := by
  have h1 : (((m : ℝ) : ℂ) + ((n : ℝ) : ℂ) * hexRoot) =
      (((m' : ℝ) : ℂ) + ((n' : ℝ) : ℂ) * hexRoot) := by
    apply mul_right_cancel₀ ha0
    simp only [zsmul_eq_mul] at h
    push_cast
    linear_combination h
  obtain ⟨h2, h3⟩ := comb_inj h1
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Proposition 4.1, Step 1, for the rotation through `-π/3`: a shortest vector and its
image under the rotation form a basis of the lattice. -/
theorem hexagonal_lattice_basis (Λ : AddSubgroup ℂ) (a : ℂ) (haΛ : a ∈ Λ) (ha0 : a ≠ 0)
    (hmin : ∀ z ∈ Λ, z ≠ 0 → ‖a‖ ≤ ‖z‖)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * Complex.I) * z ∈ Λ) :
    ∀ z ∈ Λ, ∃! mn : ℤ × ℤ,
      z = mn.1 • a + mn.2 • (Complex.exp (-(Real.pi / 3) * Complex.I) * a) := by
  intro z hz
  obtain ⟨m, n, hmn⟩ := IsShortest.exists_int_comb ⟨haΛ, ha0, hmin⟩ hR hz
  refine ⟨(m, n), hmn, ?_⟩
  rintro ⟨m', n'⟩ h'
  obtain ⟨h1, h2⟩ := int_comb_inj ha0 (h'.symm.trans hmn)
  exact Prod.ext h1 h2

/-- The lattice is the subgroup generated by `a` and `w * a`. -/
theorem IsShortest.eq_closure {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) : Λ = AddSubgroup.closure {a, hexRoot * a} := by
  apply le_antisymm
  · intro z hz
    obtain ⟨m, n, rfl⟩ := ha.exists_int_comb hR hz
    exact AddSubgroup.add_mem _
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) m)
      (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (by simp)) n)
  · rw [AddSubgroup.closure_le]
    rintro z (rfl | rfl)
    · exact ha.1
    · exact hR a ha.1

/-! ### Existence of a shortest vector -/

theorem finite_closedBall_inter (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (c : ℂ) (r : ℝ) :
    (closedBall c r ∩ (Λ : Set ℂ)).Finite :=
  Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    AddSubgroup.isClosed_of_discreteTopology

/-- A nontrivial discrete subgroup of the plane has a shortest nonzero element. -/
theorem exists_isShortest (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥) :
    ∃ a, IsShortest Λ a := by
  obtain ⟨b, hbΛ, hb0⟩ := Λ.bot_or_exists_ne_zero.resolve_left hΛ
  have hfin : ((closedBall 0 ‖b‖ ∩ (Λ : Set ℂ)) \ {0}).Finite :=
    (finite_closedBall_inter Λ 0 ‖b‖).sdiff
  have hb : b ∈ (closedBall 0 ‖b‖ ∩ (Λ : Set ℂ)) \ {0} :=
    ⟨⟨mem_closedBall_zero_iff.mpr le_rfl, hbΛ⟩, hb0⟩
  obtain ⟨a, ⟨⟨haB, haΛ⟩, ha0⟩, hmin⟩ := Set.exists_min_image _ (fun z : ℂ => ‖z‖) hfin ⟨b, hb⟩
  refine ⟨a, haΛ, ha0, fun z hz hz0 => ?_⟩
  by_cases hzb : ‖z‖ ≤ ‖b‖
  · exact hmin z ⟨⟨mem_closedBall_zero_iff.mpr hzb, hz⟩, hz0⟩
  · exact (hmin b hb).trans (not_le.mp hzb).le

/-- A subgroup with a shortest nonzero element is discrete. -/
theorem IsShortest.discreteTopology {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a) :
    DiscreteTopology Λ :=
  DiscreteTopology.of_forall_le_dist (norm_pos_iff.mpr ha.2.1) fun u v huv => by
    change ‖a‖ ≤ dist (u : ℂ) v
    rw [dist_eq_norm]
    exact ha.2.2 _ (Λ.sub_mem u.2 v.2) (sub_ne_zero.mpr (Subtype.coe_injective.ne huv))

/-! ### The Voronoi cell -/

/-- The closed Voronoi cell of `0`: the points for which `0` is a nearest element of `Λ`. -/
def voronoi (Λ : AddSubgroup ℂ) : Set ℂ := {z | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖}

/-- The six vectors `±a, ±wa, ±(a - wa)`. -/
def hexNeighbours (a : ℂ) : Set ℂ :=
  {a, -a, hexRoot * a, -(hexRoot * a), a - hexRoot * a, -(a - hexRoot * a)}

/-- The six neighbour inequalities define a hexagon when a is nonzero. -/
def hexCell (a : ℂ) : Set ℂ := {z | ∀ l ∈ hexNeighbours a, ‖z‖ ≤ ‖z - l‖}

theorem norm_sub_sq_comb (a : ℂ) (x y s t : ℝ) :
    ‖((x : ℂ) + y * hexRoot) * a - ((s : ℂ) + t * hexRoot) * a‖ ^ 2 =
      ‖((x : ℂ) + y * hexRoot) * a‖ ^ 2 +
        (s ^ 2 + s * t + t ^ 2 - ((2 * x + y) * s + (x + 2 * y) * t)) * ‖a‖ ^ 2 := by
  have h : ((x : ℂ) + y * hexRoot) * a - ((s : ℂ) + t * hexRoot) * a =
      (((x - s : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * hexRoot) * a := by
    push_cast
    ring
  rw [h]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_mul, normSq_comb]
  ring

theorem norm_le_sub_iff {a l : ℂ} (ha0 : a ≠ 0) (x y s t : ℝ)
    (hl : l = ((s : ℂ) + t * hexRoot) * a) :
    ‖((x : ℂ) + y * hexRoot) * a‖ ≤ ‖((x : ℂ) + y * hexRoot) * a - l‖ ↔
      (2 * x + y) * s + (x + 2 * y) * t ≤ s ^ 2 + s * t + t ^ 2 := by
  have ha : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha0) 2
  rw [hl, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_comb,
    le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_right ha, sub_nonneg]

theorem norm_lt_sub_iff {a l : ℂ} (ha0 : a ≠ 0) (x y s t : ℝ)
    (hl : l = ((s : ℂ) + t * hexRoot) * a) :
    ‖((x : ℂ) + y * hexRoot) * a‖ < ‖((x : ℂ) + y * hexRoot) * a - l‖ ↔
      (2 * x + y) * s + (x + 2 * y) * t < s ^ 2 + s * t + t ^ 2 := by
  have ha : 0 < ‖a‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha0) 2
  rw [hl, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_comb,
    lt_add_iff_pos_right, mul_pos_iff_of_pos_right ha, sub_pos]

/-- The six bisector inequalities in the coordinates of the basis `a, w * a`. -/
theorem mem_hexCell_comb {a : ℂ} (ha0 : a ≠ 0) (x y : ℝ) :
    ((x : ℂ) + y * hexRoot) * a ∈ hexCell a ↔
      |2 * x + y| ≤ 1 ∧ |x + 2 * y| ≤ 1 ∧ |(2 * x + y) - (x + 2 * y)| ≤ 1 := by
  have h1 := norm_le_sub_iff (l := a) ha0 x y 1 0 (by push_cast; ring)
  have h2 := norm_le_sub_iff (l := -a) ha0 x y (-1) 0 (by push_cast; ring)
  have h3 := norm_le_sub_iff (l := hexRoot * a) ha0 x y 0 1 (by push_cast; ring)
  have h4 := norm_le_sub_iff (l := -(hexRoot * a)) ha0 x y 0 (-1) (by push_cast; ring)
  have h5 := norm_le_sub_iff (l := a - hexRoot * a) ha0 x y 1 (-1) (by push_cast; ring)
  have h6 := norm_le_sub_iff (l := -(a - hexRoot * a)) ha0 x y (-1) 1 (by push_cast; ring)
  simp only [hexCell, hexNeighbours, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  rw [h1, h2, h3, h4, h5, h6, abs_le, abs_le, abs_le]
  constructor
  · rintro ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  · rintro ⟨⟨k1, k2⟩, ⟨k3, k4⟩, ⟨k5, k6⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- On the hexagon `|p|, |q|, |p - q| ≤ 1` a linear form is bounded by the hexagonal norm. -/
theorem lin_le_of_abs_le {p q m n M : ℝ} (hp : |p| ≤ 1) (hq : |q| ≤ 1) (hpq : |p - q| ≤ 1)
    (hm : |m| ≤ M) (hn : |n| ≤ M) (hmn : |m + n| ≤ M) : p * m + q * n ≤ M := by
  obtain ⟨p1, p2⟩ := abs_le.mp hp
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  obtain ⟨r1, r2⟩ := abs_le.mp hpq
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  obtain ⟨n1, n2⟩ := abs_le.mp hn
  obtain ⟨s1, s2⟩ := abs_le.mp hmn
  rcases le_total 0 m with hm0 | hm0 <;> rcases le_total 0 n with hn0 | hn0
  · linarith [mul_le_mul_of_nonneg_right p2 hm0, mul_le_mul_of_nonneg_right q2 hn0]
  · rcases le_total 0 (m + n) with hs | hs
    · linarith [mul_le_mul_of_nonneg_right p2 hs, mul_le_mul_of_nonpos_right r1 hn0,
        show p * m + q * n = p * (m + n) - (p - q) * n by ring,
        mul_nonneg (sub_nonneg.mpr r2) (neg_nonneg.mpr hn0),
        show (1 - (p - q)) * -n = -n + (p - q) * n by ring]
    · linarith [mul_nonneg (sub_nonneg.mpr r2) hm0,
        mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1) (neg_nonneg.mpr hs),
        show (1 - (p - q)) * m + (q + 1) * -(m + n) = -n - (p * m + q * n) by ring]
  · rcases le_total 0 (m + n) with hs | hs
    · linarith [mul_nonneg (sub_nonneg.mpr q2) hs,
        mul_nonneg (by linarith : (0 : ℝ) ≤ (p - q) + 1) (neg_nonneg.mpr hm0),
        show (1 - q) * (m + n) + ((p - q) + 1) * -m = n - (p * m + q * n) by ring]
    · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p + 1) (neg_nonneg.mpr hs),
        mul_nonneg (by linarith : (0 : ℝ) ≤ (p - q) + 1) hn0,
        show (p + 1) * -(m + n) + ((p - q) + 1) * n = -m - (p * m + q * n) by ring]
  · linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p + 1) (neg_nonneg.mpr hm0),
      mul_nonneg (by linarith : (0 : ℝ) ≤ q + 1) (neg_nonneg.mpr hn0),
      show (p + 1) * -m + (q + 1) * -n = -(m + n) - (p * m + q * n) by ring]

theorem abs_lt_of_three_mul_sq_le {t Q : ℤ} (h : 3 * t ^ 2 ≤ 4 * Q) (hQ : 3 ≤ Q) : |t| < Q := by
  by_contra hc
  have hc' : Q ≤ |t| := not_lt.mp hc
  have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith

/-- Outside `0` and the six neighbours the norm form exceeds the hexagonal norm. -/
theorem abs_lt_form {m n : ℤ} (hfar : 2 ≤ |m| ∨ 2 ≤ |n| ∨ 2 ≤ |m + n|) :
    |m| < m ^ 2 + m * n + n ^ 2 ∧ |n| < m ^ 2 + m * n + n ^ 2 ∧
      |m + n| < m ^ 2 + m * n + n ^ 2 := by
  have h1 : 3 * m ^ 2 ≤ 4 * (m ^ 2 + m * n + n ^ 2) := by nlinarith [sq_nonneg (m + 2 * n)]
  have h2 : 3 * n ^ 2 ≤ 4 * (m ^ 2 + m * n + n ^ 2) := by nlinarith [sq_nonneg (2 * m + n)]
  have h3 : 3 * (m + n) ^ 2 ≤ 4 * (m ^ 2 + m * n + n ^ 2) := by nlinarith [sq_nonneg (m - n)]
  have hQ : 3 ≤ m ^ 2 + m * n + n ^ 2 := by
    rcases hfar with h | h | h
    · nlinarith [sq_abs m]
    · nlinarith [sq_abs n]
    · nlinarith [sq_abs (m + n)]
  exact ⟨abs_lt_of_three_mul_sq_le h1 hQ, abs_lt_of_three_mul_sq_le h2 hQ,
    abs_lt_of_three_mul_sq_le h3 hQ⟩

theorem int_comb_near (a : ℂ) {m n : ℤ} (hnear : ¬(2 ≤ |m| ∨ 2 ≤ |n| ∨ 2 ≤ |m + n|)) :
    m • a + n • (hexRoot * a) = 0 ∨ m • a + n • (hexRoot * a) ∈ hexNeighbours a := by
  simp only [not_or, not_le, abs_lt] at hnear
  have hcases : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨
      (m = 0 ∧ n = -1) ∨ (m = 1 ∧ n = -1) ∨ (m = -1 ∧ n = 1) := by omega
  simp only [hexNeighbours, mem_insert_iff, mem_singleton_iff, zsmul_eq_mul]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (by push_cast; ring)
  · exact Or.inr (Or.inl (by push_cast; ring))
  · exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by push_cast; ring))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast; ring)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by push_cast; ring))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by push_cast; ring))))))

/-- A point of the hexagon is strictly closer to `0` than to every far lattice vector. -/
theorem norm_lt_sub_of_far {a z : ℂ} (ha0 : a ≠ 0) (hz : z ∈ hexCell a) {m n : ℤ}
    (hfar : 2 ≤ |m| ∨ 2 ≤ |n| ∨ 2 ≤ |m + n|) :
    ‖z‖ < ‖z - (m • a + n • (hexRoot * a))‖ := by
  obtain ⟨x, y, hxy⟩ := exists_comb (z / a)
  obtain rfl : z = ((x : ℂ) + y * hexRoot) * a := by rw [← hxy, div_mul_cancel₀ z ha0]
  obtain ⟨hp, hq, hpq⟩ := (mem_hexCell_comb ha0 x y).mp hz
  rw [norm_lt_sub_iff ha0 x y m n (by simp only [zsmul_eq_mul]; push_cast; ring)]
  obtain ⟨h1, h2, h3⟩ := abs_lt_form hfar
  have h1' : |(m : ℝ)| ≤ (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt h1
  have h2' : |(n : ℝ)| ≤ (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt h2
  have h3' : |(m : ℝ) + n| ≤ (m : ℝ) ^ 2 + m * n + (n : ℝ) ^ 2 - 1 := by
    exact_mod_cast Int.le_sub_one_of_lt h3
  linarith [lin_le_of_abs_le hp hq hpq h1' h2' h3']

theorem IsShortest.hexNeighbours_subset {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) : hexNeighbours a ⊆ Λ := by
  have h1 := ha.1
  have h2 := hR a h1
  rintro l (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [h1, Λ.neg_mem h1, h2, Λ.neg_mem h2, Λ.sub_mem h1 h2, Λ.neg_mem (Λ.sub_mem h1 h2)]

/-- The Voronoi cell of the lattice is the hexagon of the six neighbours. -/
theorem IsShortest.voronoi_eq_hexCell {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) : voronoi Λ = hexCell a := by
  apply Subset.antisymm
  · exact fun z hz l hl => hz l (ha.hexNeighbours_subset hR hl)
  · intro z hz l hl
    obtain ⟨m, n, rfl⟩ := ha.exists_int_comb hR hl
    by_cases hfar : 2 ≤ |m| ∨ 2 ≤ |n| ∨ 2 ≤ |m + n|
    · exact (norm_lt_sub_of_far ha.2.1 hz hfar).le
    · rcases int_comb_near a hfar with h | h
      · rw [h, sub_zero]
      · exact hz _ h

/-- The other lattice vectors do not touch the Voronoi cell. -/
theorem IsShortest.norm_lt_sub {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) {z l : ℂ} (hz : z ∈ voronoi Λ) (hl : l ∈ Λ)
    (hl0 : l ≠ 0) (hl6 : l ∉ hexNeighbours a) : ‖z‖ < ‖z - l‖ := by
  rw [ha.voronoi_eq_hexCell hR] at hz
  obtain ⟨m, n, rfl⟩ := ha.exists_int_comb hR hl
  by_cases hfar : 2 ≤ |m| ∨ 2 ≤ |n| ∨ 2 ≤ |m + n|
  · exact norm_lt_sub_of_far ha.2.1 hz hfar
  · exact absurd (int_comb_near a hfar) (not_or.mpr ⟨hl0, hl6⟩)

/-! ### Regularity of the hexagon -/

theorem hexRoot_pow_three : hexRoot ^ 3 = -1 := by
  linear_combination (hexRoot + 1) * hexRoot_sq

/-- The six neighbours are the images of `a` under the powers of the rotation. -/
theorem mem_hexNeighbours_iff {a l : ℂ} :
    l ∈ hexNeighbours a ↔ ∃ k < 6, l = hexRoot ^ k * a := by
  have h2 := hexRoot_sq
  have h3 := hexRoot_pow_three
  have h4 : hexRoot ^ 4 = -hexRoot := by linear_combination hexRoot * h3
  have h5 : hexRoot ^ 5 = 1 - hexRoot := by linear_combination hexRoot ^ 2 * h3 - h2
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, by norm_num, by rw [h]; ring⟩
    · exact ⟨3, by norm_num, by rw [h, h3]; ring⟩
    · exact ⟨1, by norm_num, by rw [h]; ring⟩
    · exact ⟨4, by norm_num, by rw [h, h4]; ring⟩
    · exact ⟨5, by norm_num, by rw [h, h5]; ring⟩
    · exact ⟨2, by norm_num, by rw [h, h2]; ring⟩
  · rintro ⟨k, hk, rfl⟩
    simp only [hexNeighbours, mem_insert_iff, mem_singleton_iff]
    interval_cases k
    · exact Or.inl (by ring)
    · exact Or.inr (Or.inr (Or.inl (by ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h2]; ring)))))
    · exact Or.inr (Or.inl (by rw [h3]; ring))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h4]; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h5]; ring)))))

theorem norm_le_sub_iff_re (z l : ℂ) :
    ‖z‖ ≤ ‖z - l‖ ↔ (z * (starRingEnd ℂ) l).re ≤ ‖l‖ ^ 2 / 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  constructor <;> intro h <;> linarith

/-- The six inequalities describe the cell. For nonzero a the bounding lines
are at distance ‖a‖/2 from zero, with normals spaced by angles of π/3. -/
theorem hexCell_eq_halfPlanes (a : ℂ) :
    hexCell a = {z | ∀ k < 6, (z * (starRingEnd ℂ) (hexRoot ^ k * a)).re ≤ ‖a‖ ^ 2 / 2} := by
  have hnorm : ∀ k : ℕ, ‖hexRoot ^ k * a‖ = ‖a‖ := fun k => by
    rw [norm_mul, norm_pow, norm_hexRoot, one_pow, one_mul]
  ext z
  constructor
  · intro hz k hk
    have h := (norm_le_sub_iff_re z _).mp (hz _ (mem_hexNeighbours_iff.mpr ⟨k, hk, rfl⟩))
    rwa [hnorm] at h
  · intro hz l hl
    obtain ⟨k, hk, rfl⟩ := mem_hexNeighbours_iff.mp hl
    rw [norm_le_sub_iff_re, hnorm]
    exact hz k hk

/-- The Voronoi cell is invariant under the rotation. -/
theorem hexRoot_mul_mem_voronoi_iff {Λ : AddSubgroup ℂ} (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ)
    (z : ℂ) : hexRoot * z ∈ voronoi Λ ↔ z ∈ voronoi Λ := by
  have hiso : ∀ v : ℂ, ‖hexRoot * v‖ = ‖v‖ := fun v => by
    rw [norm_mul, norm_hexRoot, one_mul]
  constructor
  · intro hz l hl
    have h := hz _ (hR l hl)
    rwa [← mul_sub, hiso, hiso] at h
  · intro hz l hl
    have h := hz _ (Λ.sub_mem hl (hR l hl))
    have hl' : hexRoot * z - l = hexRoot * (z - (l - hexRoot * l)) := by
      linear_combination (-l) * hexRoot_sq
    rwa [hl', hiso, hiso]

/-! ### The quotient torus -/

/-- The translates of the Voronoi cell cover the plane. -/
theorem exists_sub_mem_voronoi (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (z : ℂ) :
    ∃ l ∈ Λ, z - l ∈ voronoi Λ := by
  have h0 : (0 : ℂ) ∈ closedBall z ‖z‖ ∩ (Λ : Set ℂ) :=
    ⟨by rw [mem_closedBall, dist_eq_norm, zero_sub, norm_neg], Λ.zero_mem⟩
  obtain ⟨l, ⟨-, hlΛ⟩, hmin⟩ := Set.exists_min_image _ (fun v : ℂ => ‖z - v‖)
    (finite_closedBall_inter Λ z ‖z‖) ⟨0, h0⟩
  refine ⟨l, hlΛ, fun v hv => ?_⟩
  rw [sub_sub]
  by_cases hball : l + v ∈ closedBall z ‖z‖
  · exact hmin _ ⟨hball, Λ.add_mem hlΛ hv⟩
  · rw [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hball
    have h := hmin 0 h0
    simp only [sub_zero] at h
    exact h.trans hball.le

/-- Two different points of the cell with the same image in the torus lie on opposite
sides: their difference is one of the six neighbours and both are on its bisectors. -/
theorem IsShortest.voronoi_glue {Λ : AddSubgroup ℂ} {a : ℂ} (ha : IsShortest Λ a)
    (hR : ∀ z ∈ Λ, hexRoot * z ∈ Λ) {z z' : ℂ} (hz : z ∈ voronoi Λ) (hz' : z' ∈ voronoi Λ)
    (hsub : z - z' ∈ Λ) (hne : z ≠ z') :
    z - z' ∈ hexNeighbours a ∧ ‖z‖ = ‖z - (z - z')‖ ∧ ‖z'‖ = ‖z' - -(z - z')‖ := by
  have h1 := hz _ hsub
  have h2 := hz' _ (Λ.neg_mem hsub)
  have e1 : z - (z - z') = z' := by ring
  have e2 : z' - -(z - z') = z := by ring
  rw [e1] at h1
  rw [e2] at h2
  have heq := le_antisymm h1 h2
  refine ⟨?_, by rw [e1, heq], by rw [e2, heq]⟩
  by_contra h6
  have h := ha.norm_lt_sub hR hz hsub (sub_ne_zero.mpr hne) h6
  rw [e1] at h
  exact h.ne heq

/-- Conversely the translation by `-l` maps the side of `l` into the side of `-l`. -/
theorem sub_mem_voronoi_of_side {Λ : AddSubgroup ℂ} {z l : ℂ} (hz : z ∈ voronoi Λ)
    (hl : l ∈ Λ) (hside : ‖z‖ = ‖z - l‖) :
    z - l ∈ voronoi Λ ∧ ‖z - l‖ = ‖(z - l) - -l‖ := by
  refine ⟨fun v hv => ?_, by rw [sub_neg_eq_add, sub_add_cancel, hside]⟩
  rw [← hside, sub_sub]
  exact hz _ (Λ.add_mem hl hv)

/-- Proposition 4.1, Step 1, for the printed angle: a nontrivial discrete subgroup of the
plane that is invariant under the rotation through `-π/3` has a shortest vector `a`; this
vector and its image form a basis, and the Voronoi cell is the regular hexagon whose sides
bisect the six rotated copies of `a`. -/
theorem hexagonal_lattice (Λ : AddSubgroup ℂ) [DiscreteTopology Λ] (hΛ : Λ ≠ ⊥)
    (hR : ∀ z ∈ Λ, Complex.exp (-(Real.pi / 3) * Complex.I) * z ∈ Λ) :
    ∃ a ∈ Λ, a ≠ 0 ∧ (∀ z ∈ Λ, z ≠ 0 → ‖a‖ ≤ ‖z‖) ∧
      (∀ z ∈ Λ, ∃! mn : ℤ × ℤ,
        z = mn.1 • a + mn.2 • (Complex.exp (-(Real.pi / 3) * Complex.I) * a)) ∧
      {z : ℂ | ∀ l ∈ Λ, ‖z‖ ≤ ‖z - l‖} =
        {z : ℂ | ∀ k < 6, (z * (starRingEnd ℂ)
          (Complex.exp (-(Real.pi / 3) * Complex.I) ^ k * a)).re ≤ ‖a‖ ^ 2 / 2} := by
  obtain ⟨a, ha⟩ := exists_isShortest Λ hΛ
  exact ⟨a, ha.1, ha.2.1, ha.2.2, hexagonal_lattice_basis Λ a ha.1 ha.2.1 ha.2.2 hR,
    (ha.voronoi_eq_hexCell hR).trans (hexCell_eq_halfPlanes a)⟩

end Elastic
