import QGVolMPath
import QGVolMGap4

/-! # Theorem: every four-valent vertex in general position has a gap, for all spins -/

namespace QGVol
open Complex Matrix Finset

namespace Quad
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q R D : Fin 3 → Matrix ι ι ℂ} {p q r t : ℝ} (h : Quad P Q R D p q r t)
include h

/-- some spin of the pair `1,2` occurs in every vector of total spin zero -/
theorem spin_exists {v : ι → ℂ} (hv0 : v ≠ 0) (hv : Z0 P Q R D v) :
    ∃ l : ℝ, 0 ≤ l ∧ ∃ y : ι → ℂ, y ≠ 0 ∧ Z0 P Q R D y ∧ dot P Q *ᵥ y = (al p q l : ℂ) • y := by
  have sa := dot_herm h.sP h.sQ h.QP
  obtain ⟨x, hx⟩ := Pr_exists sa hv0
  have hxa := A_Pr sa x v
  have hz : Z0 P Q R D (Pr (dot P Q) x *ᵥ v) := fun i => by
    rw [mulVec_mulVec, ← (Pr_comm sa (h.tot_a i).symm x).eq, ← mulVec_mulVec, hv i, mulVec_zero]
  obtain ⟨tau, htau⟩ : ∃ tau, tau = 2 * x + p ^ 2 + q ^ 2 - 1 / 2 := ⟨_, rfl⟩
  have ht0 : 0 ≤ tau := by
    have sL : ∀ i, (P i + Q i)ᴴ = P i + Q i := fun i => by rw [conjTranspose_add, h.sP, h.sQ]
    set y := Pr (dot P Q) x *ᵥ v
    have g := congrArg (fun X => ip y (X *ᵥ y)) (ll_sq h.QP)
    rw [h.cP, h.cQ] at g
    have e : ∀ i, ip y (((P i + Q i) * (P i + Q i)) *ᵥ y) = (nsq ((P i + Q i) *ᵥ y) : ℂ) := fun i => by
      rw [← mulVec_mulVec, ip_mv (sL i), ip_self]
    simp only [add_mulVec _ _ y, smul_mulVec, one_mulVec, hxa, ip_add, ip_smul, ip_self] at g
    simp only [← add_mulVec, e] at g
    have g' : nsq ((P 0 + Q 0) *ᵥ y) + nsq ((P 1 + Q 1) *ᵥ y) + nsq ((P 2 + Q 2) *ᵥ y) = tau * nsq y := by
      apply Complex.ofReal_injective; rw [htau]; push_cast; rw [g]; ring
    have : 0 ≤ tau * nsq y := by rw [← g']; exact add_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) (nsq_nonneg _)
    exact nonneg_of_mul_nonneg_left this (nsq_pos hx)
  have hs := Real.sq_sqrt (show 0 ≤ 1 + 4 * tau by linarith)
  have hs1 : 1 ≤ √(1 + 4 * tau) := Real.one_le_sqrt.2 (by linarith)
  have hxl : x = al p q ((√(1 + 4 * tau) - 1) / 2) := by unfold al; linear_combination (-1 / 8) * hs - (1 / 2) * htau
  exact ⟨(√(1 + 4 * tau) - 1) / 2, by linarith, _, hx, hz, by rw [hxa, ← hxl]⟩

/-- `T` maps vectors of total spin zero to such vectors -/
theorem T_Z0 {v : ι → ℂ} (hv : Z0 P Q R D v) : Z0 P Q R D (triple P Q R *ᵥ v) := fun i => by
  have e : triple P Q R = I • (dot P Q * dot Q R - dot Q R * dot P Q) := by rw [h.com_ab, smul_smul]; simp
  have c : Commute (P i + Q i + R i + D i) (triple P Q R) := by
    rw [e]; exact (((h.tot_a i).mul_right (h.tot_b i)).sub_right ((h.tot_b i).mul_right (h.tot_a i))).smul_right _
  rw [mulVec_mulVec, c.eq, ← mulVec_mulVec, hv i, mulVec_zero]
end Quad

section
/-- the four edges in any order -/
theorem quad (d : Fin 4 → ℕ) {a b c e : Fin 4} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ e) (h4 : b ≠ c) (h5 : b ≠ e) (h6 : c ≠ e) :
    Quad (Jop d a) (Jop d b) (Jop d c) (Jop d e) (((d a : ℝ) + 1) / 2) (((d b : ℝ) + 1) / 2) (((d c : ℝ) + 1) / 2) (((d e : ℝ) + 1) / 2) where
  hP := Jop_su2 d a
  hQ := Jop_su2 d b
  hR := Jop_su2 d c
  hD := Jop_su2 d e
  QP := Jop_comm d h1.symm
  RP := Jop_comm d h2.symm
  DP := Jop_comm d h3.symm
  RQ := Jop_comm d h4.symm
  DQ := Jop_comm d h5.symm
  DR := Jop_comm d h6.symm
  cP := by rw [Jop_cas]; push_cast; rfl
  cQ := by rw [Jop_cas]; push_cast; rfl
  cR := by rw [Jop_cas]; push_cast; rfl
  cD := by rw [Jop_cas]; push_cast; rfl
  sP := Jop_herm d a
  sQ := Jop_herm d b
  sR := Jop_herm d c
  sD := Jop_herm d e

variable {d : Fin 4 → ℕ} {v : Idx d → ℂ}

theorem half_le (n : ℕ) : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / 2 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

theorem z0_perm (hv : Inv d v) {a b c e : Fin 4} (hs : ∀ i, Jop d a i + Jop d b i + Jop d c i + Jop d e i = ∑ K, Jop d K i) :
    Quad.Z0 (Jop d a) (Jop d b) (Jop d c) (Jop d e) v := fun i => by rw [hs, hv i]

/-- **Theorem (four edges).** For all spins `d K / 2`: every non-zero eigenvalue `l` of `J_0·(J_1×J_2)` on gauge invariant vectors satisfies
`|l| ≥ (min(j_0+j_1, j_2+j_3) + 1)/(16 √2)` and `|l| ≥ (2 j_K + 3)/(48 √2)` for each edge `K`. -/
theorem four_edges (hv0 : v ≠ 0) (hv : Inv d v) {l : ℝ} (hl : l ≠ 0)
    (h : triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ v = (l : ℂ) • v) :
    (min (((d 0 : ℝ) + d 1) / 2) (((d 2 : ℝ) + d 3) / 2) + 1) / (16 * √2) ≤ |l| ∧ ∀ K, ((d K : ℝ) + 3) / (48 * √2) ≤ |l| := by
  have q1 := quad d (a := 0) (b := 1) (c := 2) (e := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q2 := quad d (a := 0) (b := 2) (c := 1) (e := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have q3 := quad d (a := 0) (b := 3) (c := 1) (e := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z1 := z0_perm hv (a := 0) (b := 1) (c := 2) (e := 3) (fun i => by rw [Fin.sum_univ_four])
  have z2 := z0_perm hv (a := 0) (b := 2) (c := 1) (e := 3) (fun i => by rw [Fin.sum_univ_four]; abel)
  have z3 := z0_perm hv (a := 0) (b := 3) (c := 1) (e := 2) (fun i => by rw [Fin.sum_univ_four]; abel)
  have t2 : triple (Jop d 0) (Jop d 2) (Jop d 1) *ᵥ v = ((-l : ℝ) : ℂ) • v := by
    rw [triple_swap (A := Jop d 0) (B := Jop d 1) (C := Jop d 2) (Jop_comm d (by decide)), neg_mulVec, h]; push_cast; module
  have t3 : triple (Jop d 0) (Jop d 3) (Jop d 1) *ᵥ v = (l : ℂ) • v := by
    have e1 := triple_kill (Jop d 0) (Jop d 1) (fun a => Jop d 0 a + Jop d 1 a + Jop d 2 a + Jop d 3 a) z1
    have e2 := triple_self (Jop_su2 d 0) (Jop_su2 d 1) (Jop_comm d (by decide))
    rw [triple_add (Jop d 0) (Jop d 1) (fun a => Jop d 0 a + Jop d 1 a + Jop d 2 a) (Jop d 3),
      triple_add (Jop d 0) (Jop d 1) (fun a => Jop d 0 a + Jop d 1 a) (Jop d 2), triple_add (Jop d 0) (Jop d 1) (Jop d 0) (Jop d 1), e2, zero_add,
      add_mulVec, h] at e1
    rw [triple_swap (A := Jop d 0) (B := Jop d 1) (C := Jop d 3) (Jop_comm d (by decide)), neg_mulVec]
    exact (eq_neg_of_add_eq_zero_left e1).symm
  have g1 := q1.gap (half_le _) (half_le _) (half_le _) (half_le _) hv0 z1 hl h
  have g2 := q2.gap (half_le _) (half_le _) (half_le _) (half_le _) hv0 z2 (neg_ne_zero.2 hl) t2
  have g3 := q3.gap (half_le _) (half_le _) (half_le _) (half_le _) hv0 z3 hl t3
  rw [abs_neg] at g2
  have hi_eq : ∀ a b c e : ℕ, Quad.hi (((a : ℝ) + 1) / 2) (((b : ℝ) + 1) / 2) (((c : ℝ) + 1) / 2) (((e : ℝ) + 1) / 2)
      = ((min (a + b) (c + e) : ℕ) : ℝ) / 2 + 1 := fun a b c e => by
    unfold Quad.hi
    rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2), ← min_add_add_right]
    push_cast; congr 1 <;> ring
  rw [hi_eq, div_le_iff₀ (by positivity)] at g1 g2 g3
  constructor
  · rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) g1
    rw [Nat.cast_min, ← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  · -- polygon inequalities
    obtain ⟨m, hm0, y, hy0, hy, hya⟩ := q1.spin_exists hv0 z1
    obtain ⟨o1, o2⟩ := q1.ok (half_le _) (half_le _) (half_le _) (half_le _) hm0 hy0 hy hya
    rw [hi_eq] at o2
    have o3 := (le_max_left _ _).trans o1
    have o4 := (le_max_right _ _).trans o1
    rw [abs_le] at o3 o4
    have w1 : ((min (d 0 + d 1) (d 2 + d 3) : ℕ) : ℝ) ≤ ((d 0 + d 1 : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
    have w2 : ((min (d 0 + d 1) (d 2 + d 3) : ℕ) : ℝ) ≤ ((d 2 + d 3 : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
    have p0 : d 0 ≤ d 1 + d 2 + d 3 := by
      have : (d 0 : ℝ) ≤ ((d 1 + d 2 + d 3 : ℕ) : ℝ) := by push_cast at o2 w1 w2 ⊢; linarith [o3.1, o3.2]
      exact_mod_cast this
    have p1 : d 1 ≤ d 0 + d 2 + d 3 := by
      have : (d 1 : ℝ) ≤ ((d 0 + d 2 + d 3 : ℕ) : ℝ) := by push_cast at o2 w1 w2 ⊢; linarith [o3.1, o3.2]
      exact_mod_cast this
    have p2 : d 2 ≤ d 0 + d 1 + d 3 := by
      have : (d 2 : ℝ) ≤ ((d 0 + d 1 + d 3 : ℕ) : ℝ) := by push_cast at o2 w1 w2 ⊢; linarith [o4.1, o4.2]
      exact_mod_cast this
    have p3 : d 3 ≤ d 0 + d 1 + d 2 := by
      have : (d 3 : ℝ) ≤ ((d 0 + d 1 + d 2 : ℕ) : ℝ) := by push_cast at o2 w1 w2 ⊢; linarith [o4.1, o4.2]
      exact_mod_cast this
    intro K
    rw [div_le_iff₀ (by positivity)]
    have c : 2 * d K ≤ 3 * min (d 0 + d 1) (d 2 + d 3) ∨ 2 * d K ≤ 3 * min (d 0 + d 2) (d 1 + d 3) ∨ 2 * d K ≤ 3 * min (d 0 + d 3) (d 1 + d 2) := by
      fin_cases K <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
    rcases c with c | c | c <;>
    · have c' := (Nat.cast_le (α := ℝ)).2 c
      push_cast at c' g1 g2 g3
      linarith

/-- **The gap at four edges.** At every four-valent vertex in general position every non-zero eigenvalue `x` of `Q` on gauge invariant vectors
satisfies `|x| ≥ (2 j_K + 3)/(24 √2)` for each edge `K`: it is bounded away from zero and grows with the largest spin. -/
theorem Q_gap_four (t : Fin 4 → Fin 3 → ℝ) (hgp : ∀ K L O : Fin 4, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0)
    (hv0 : v ≠ 0) (hv : Inv d v) {x : ℝ} (hx : x ≠ 0) (h : Qop t d *ᵥ v = (x : ℂ) • v) (K : Fin 4) : ((d K : ℝ) + 3) / (24 * √2) ≤ |x| := by
  rw [Q_four t hv] at h
  set τ := eps t 0 1 2 - eps t 0 1 3 + eps t 0 2 3 - eps t 1 2 3 with hτ
  have hτ0 : τ ≠ 0 := by
    intro h1
    rw [h1, ofReal_zero, zero_smul] at h
    exact (smul_ne_zero (by exact_mod_cast hx) hv0) h.symm
  have hτ2 : 2 ≤ |τ| := by
    revert hτ0
    rw [hτ]
    rcases eps_pm (hgp 0 1 2 (by decide) (by decide)) with a | a <;> rcases eps_pm (hgp 0 1 3 (by decide) (by decide)) with b | b <;>
      rcases eps_pm (hgp 0 2 3 (by decide) (by decide)) with c | c <;> rcases eps_pm (hgp 1 2 3 (by decide) (by decide)) with e | e <;>
      rw [a, b, c, e] <;> norm_num
  have h2 : triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ v = ((x / τ : ℝ) : ℂ) • v := by
    have hc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ0
    refine smul_right_injective _ hc ?_
    change (τ : ℂ) • _ = (τ : ℂ) • _
    rw [h, smul_smul]; congr 1; push_cast; field_simp
  have h3 := (four_edges hv0 hv (div_ne_zero hx hτ0) h2).2 K
  rw [abs_div, le_div_iff₀ (by linarith)] at h3
  refine le_trans ?_ h3
  have e : ((d K : ℝ) + 3) / (24 * √2) = ((d K : ℝ) + 3) / (48 * √2) * 2 := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hτ2 (by positivity)

/-- **The smallest non-zero volume at four edges.** Every non-zero eigenvalue `y` of the volume operator on gauge invariant vectors of a
four-valent vertex in general position satisfies `y² ≥ (2 j_K + 3)/(6 √2)`; in particular `y > 1/2` for all spins together. -/
theorem volume_gap_four (t : Fin 4 → Fin 3 → ℝ) (hgp : ∀ K L O : Fin 4, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0)
    (hv0 : v ≠ 0) (hv : Inv d v) {y : ℝ} (hy : 0 < y) (h : Vol t d *ᵥ v = (y : ℂ) • v) :
    (∀ K, ((d K : ℝ) + 3) / (6 * √2) ≤ y ^ 2) ∧ 1 / 2 < y := by
  have q1 := quad d (a := 0) (b := 1) (c := 2) (e := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z1 := z0_perm hv (a := 0) (b := 1) (c := 2) (e := 3) (fun i => by rw [Fin.sum_univ_four])
  have hQQ : Qop t d *ᵥ (Qop t d *ᵥ v) = (((y ^ 2 / 4) ^ 2 : ℝ) : ℂ) • v := by
    have h1 := congrArg (· *ᵥ v) (Vol_spec t d).2
    rw [QBR_eq, conjTranspose_smul, Qop_herm] at h1
    have h2 : (Vol t d ^ 4) *ᵥ v = ((y : ℂ) ^ 4) • v := by
      have : Vol t d ^ 4 = Vol t d * (Vol t d * (Vol t d * Vol t d)) := by noncomm_ring
      rw [this]
      simp only [← mulVec_mulVec, h, mulVec_smul, smul_smul]
      congr 1; ring
    have h3 : star (-4 * I) * (-4 * I) = (16 : ℂ) := by
      rw [star_mul', show star I = -I from Complex.conj_I, show star (-4 : ℂ) = -4 by simp]; linear_combination (-16) * I_sq
    simp only [h2, smul_mul_assoc, mul_smul_comm, smul_smul, h3, mul_comm (-4 * I) (star (-4 * I)), smul_mulVec, ← mulVec_mulVec] at h1
    have h4 : Qop t d *ᵥ (Qop t d *ᵥ v) = (1 / 16 : ℂ) • ((16 : ℂ) • Qop t d *ᵥ (Qop t d *ᵥ v)) := by module
    rw [h4, ← h1, smul_smul]; congr 1; push_cast; ring
  have hx0 : 0 < y ^ 2 / 4 := by positivity
  have key : ∀ K, ((d K : ℝ) + 3) / (24 * √2) ≤ y ^ 2 / 4 := by
    intro K
    by_cases h0 : Qop t d *ᵥ v + ((y ^ 2 / 4 : ℝ) : ℂ) • v = 0
    · have e : Qop t d *ᵥ v = ((-(y ^ 2 / 4) : ℝ) : ℂ) • v := by rw [eq_neg_of_add_eq_zero_left h0]; push_cast; module
      have := Q_gap_four t hgp hv0 hv (neg_ne_zero.2 hx0.ne') e K
      rwa [abs_neg, abs_of_pos hx0] at this
    · have hi : Inv d (Qop t d *ᵥ v + ((y ^ 2 / 4 : ℝ) : ℂ) • v) := fun a => by
        have := q1.T_Z0 z1 a
        rw [Q_four t hv, mulVec_add, mulVec_smul, mulVec_smul, hv a, smul_zero, add_zero, Fin.sum_univ_four, this, smul_zero]
      have e : Qop t d *ᵥ (Qop t d *ᵥ v + ((y ^ 2 / 4 : ℝ) : ℂ) • v) = ((y ^ 2 / 4 : ℝ) : ℂ) • (Qop t d *ᵥ v + ((y ^ 2 / 4 : ℝ) : ℂ) • v) := by
        rw [mulVec_add, hQQ, mulVec_smul]; push_cast; module
      have := Q_gap_four t hgp h0 hi hx0.ne' e K
      rwa [abs_of_pos hx0] at this
  have e6 : ∀ K, ((d K : ℝ) + 3) / (6 * √2) ≤ y ^ 2 := fun K => by
    have := key K
    have e : ((d K : ℝ) + 3) / (24 * √2) = ((d K : ℝ) + 3) / (6 * √2) / 4 := by rw [div_div]; congr 1; ring
    rw [e] at this; linarith
  refine ⟨e6, ?_⟩
  have h2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 := e6 0
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : (0 : ℝ) ≤ d 0 := Nat.cast_nonneg _
  by_contra hc
  have h5 : y ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [Real.sqrt_nonneg (2 : ℝ), mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 6 * √2)]
end

end QGVol
#print axioms QGVol.four_edges
#print axioms QGVol.Q_gap_four
#print axioms QGVol.volume_gap_four
