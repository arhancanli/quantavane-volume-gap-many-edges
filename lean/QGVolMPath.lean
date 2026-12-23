import QGVolMRange
import QGVolMReal
import QGVolVol

/-! # A gap at every four-valent vertex: the path of the pair spins `l_0, l_0+1, …` -/

namespace QGVol
open Complex Matrix Finset

section proj
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- projection to the eigenspace of the Hermitian matrix `A` to the eigenvalue `x` -/
noncomputable def Pr (A : Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ := cfc (fun y : ℝ => if y = x then (1 : ℝ) else 0) A

theorem specC (A : Matrix ι ι ℂ) (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ A) := (finite_real_spectrum (A := A)).continuousOn g

theorem Pr_herm (A : Matrix ι ι ℂ) (x : ℝ) : (Pr A x)ᴴ = Pr A x := (cfc_predicate (p := IsSelfAdjoint) (fun y : ℝ => if y = x then (1 : ℝ) else 0) A)

variable {A : Matrix ι ι ℂ} (hA : Aᴴ = A)
include hA
theorem Pr_comm {C : Matrix ι ι ℂ} (h : Commute A C) (x : ℝ) : Commute (Pr A x) C := by
  unfold Pr
  first | exact IsSelfAdjoint.commute_cfc hA h _ | exact h.cfc_real _

theorem Pr_eig {u : ι → ℂ} {m : ℝ} (h : A *ᵥ u = (m : ℂ) • u) : Pr A m *ᵥ u = u := by
  rw [Pr, cfc_eig hA _ h]; simp

theorem A_Pr (x : ℝ) (v : ι → ℂ) : A *ᵥ (Pr A x *ᵥ v) = (x : ℂ) • (Pr A x *ᵥ v) := by
  have h1 : cfc (fun y : ℝ => y) A = A := cfc_id' ℝ A hA
  have h2 : A * Pr A x = cfc (fun y : ℝ => y * (if y = x then (1 : ℝ) else 0)) A := by
    rw [cfc_mul (a := A) (f := fun y : ℝ => y) (g := fun y : ℝ => if y = x then (1 : ℝ) else 0) (hf := specC A _) (hg := specC A _), h1]; rfl
  have h3 : (fun y : ℝ => y * (if y = x then (1 : ℝ) else 0)) = fun y => x * (if y = x then (1 : ℝ) else 0) := by
    funext y; split_ifs with h
    · rw [h]
    · simp
  have h4 : A * Pr A x = (x : ℂ) • Pr A x := by
    rw [h2, h3, cfc_const_mul (r := x) (f := fun y : ℝ => if y = x then (1 : ℝ) else 0) (a := A) (hf := specC A _)]
    ext i j; simp [Pr, Matrix.smul_apply]
  rw [mulVec_mulVec, h4, smul_mulVec]

theorem sum_Pr (s : Finset ℝ) : ∑ x ∈ s, Pr A x = cfc (fun y : ℝ => if y ∈ s then (1 : ℝ) else 0) A := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, ih, Pr, ← cfc_add (a := A) (f := fun y : ℝ => if y = x then (1 : ℝ) else 0) (g := fun y : ℝ => if y ∈ s then (1 : ℝ) else 0)
      (hf := specC A _) (hg := specC A _)]
    congr 1; funext y
    by_cases h : y = x
    · subst h; simp [hx]
    · simp [h]

theorem Pr_exists {v : ι → ℂ} (hv : v ≠ 0) : ∃ x : ℝ, Pr A x *ᵥ v ≠ 0 := by
  by_contra h
  push_neg at h
  have hf := finite_real_spectrum (A := A)
  have e : ∑ x ∈ hf.toFinset, Pr A x = 1 := by
    rw [sum_Pr hA, cfc_congr (a := A) (g := fun _ => (1 : ℝ)) (fun y hy => if_pos (hf.mem_toFinset.2 hy))]
    exact cfc_const_one ℝ A hA
  apply hv
  rw [← one_mulVec v, ← e]
  have : ∀ s : Finset ℝ, (∑ x ∈ s, Pr A x) *ᵥ v = 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [sum_insert hx, add_mulVec, h, ih, add_zero]
  exact this _
end proj

section norms
variable {ι : Type*} [Fintype ι]
theorem nsq_smul (c : ℂ) (v : ι → ℂ) : nsq (c • v) = Complex.normSq c * nsq v := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sum]
theorem ip_star (u v : ι → ℂ) : (ip v u).re = (ip u v).re := by
  have : star (ip u v) = ip v u := by unfold ip; rw [star_dotProduct, star_star]
  rw [← this]; exact Complex.conj_re _
theorem ip_le (u v : ι → ℂ) : ‖ip u v‖ ≤ √(nsq u) * √(nsq v) := by
  have e : ∀ w : ι → ℂ, nsq w = ∑ i, ‖w i‖ ^ 2 := fun w => sum_congr rfl fun i _ => Complex.normSq_eq_norm_sq _
  rw [e, e]
  unfold ip dotProduct
  refine le_trans ?_ (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul]; exact le_of_eq (by simp)
theorem nsq_zero_iff {v : ι → ℂ} (h : nsq v = 0) : v = 0 := by
  by_contra h'; exact (nsq_pos h').ne' h
end norms

namespace Quad
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q R D : Fin 3 → Matrix ι ι ℂ} {p q r t : ℝ} (h : Quad P Q R D p q r t)

/-- total spin zero -/
def Z0 (P Q R D : Fin 3 → Matrix ι ι ℂ) (y : ι → ℂ) : Prop := ∀ i, (P i + Q i + R i + D i) *ᵥ y = 0

/-- the least spin of the pair -/
noncomputable def lo (p q r t : ℝ) : ℝ := max |p - q| |r - t|
/-- the largest spin of the pair, plus one -/
noncomputable def hi (p q r t : ℝ) : ℝ := min (p + q) (r + t)
include h

/-- on total spin zero the pairs `1,2` and `3,4` have the same spin -/
theorem other {l : ℝ} {y : ι → ℂ} (hy : Z0 P Q R D y) (ha : dot P Q *ᵥ y = (al p q l : ℂ) • y) : dot R D *ᵥ y = (al r t l : ℂ) • y := by
  have e : ∀ i, (P i + Q i) *ᵥ y = -((R i + D i) *ᵥ y) := fun i => by
    have := hy i
    rw [show P i + Q i + R i + D i = (P i + Q i) + (R i + D i) by abel, add_mulVec] at this
    exact eq_neg_of_add_eq_zero_left this
  have c : ∀ i, (P i + Q i) * (R i + D i) = (R i + D i) * (P i + Q i) := fun i => by
    simp only [mul_add, add_mul, h.DP, h.DQ, h.RP, h.RQ]; abel
  have f : ∀ i, ((P i + Q i) * (P i + Q i)) *ᵥ y = ((R i + D i) * (R i + D i)) *ᵥ y := fun i => by
    rw [← mulVec_mulVec, e, mulVec_neg, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_neg, neg_neg, mulVec_mulVec]
  have g1 := congrArg (· *ᵥ y) (ll_sq h.QP)
  have g2 := congrArg (· *ᵥ y) (ll_sq h.DR)
  rw [h.cP, h.cQ] at g1
  rw [h.cR, h.cD] at g2
  simp only [add_mulVec _ _ y, f, smul_mulVec, one_mulVec, ha] at g1 g2
  rw [g1] at g2
  unfold al at g2 ⊢
  push_cast at g2 ⊢
  linear_combination (norm := module) (-1 / 2 : ℂ) • g2

theorem ok (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hr : 1 / 2 ≤ r) (ht : 1 / 2 ≤ t) {l : ℝ} (hl : 0 ≤ l) {y : ι → ℂ} (hy0 : y ≠ 0) (hy : Z0 P Q R D y)
    (ha : dot P Q *ᵥ y = (al p q l : ℂ) • y) : lo p q r t ≤ l ∧ l + 1 ≤ hi p q r t := by
  obtain ⟨a1, a2⟩ := pair_ok h.hP h.hQ h.QP h.cP h.cQ h.sP h.sQ ha hp hq hl hy0
  obtain ⟨b1, b2⟩ := pair_ok h.hR h.hD h.DR h.cR h.cD h.sR h.sD (h.other hy ha) hr ht hl hy0
  exact ⟨max_le a1 b1, le_min a2 b2⟩

/-- `T` maps pair spin `0` to pair spin `1` -/
theorem elem0 {y : ι → ℂ} (hpq : p ^ 2 = q ^ 2) (hrt : r ^ 2 = t ^ 2) (hy : Z0 P Q R D y) (ha : dot P Q *ᵥ y = (al p q 0 : ℂ) • y) :
    dot P Q *ᵥ (triple P Q R *ᵥ y) = (al p q 1 : ℂ) • (triple P Q R *ᵥ y) := by
  have hbc := h.sum_abc hy
  have mab := congrArg (· *ᵥ y) h.com_ab
  have maT := congrArg (· *ᵥ y) (comm_aT h.hP h.hQ h.QP h.RP h.RQ)
  have k1 : (q : ℂ) ^ 2 = (p : ℂ) ^ 2 := by exact_mod_cast hpq.symm
  have k2 : (t : ℂ) ^ 2 = (r : ℂ) ^ 2 := by exact_mod_cast hrt.symm
  have a0 : (al p q 0 : ℂ) = 1 / 4 - (p : ℂ) ^ 2 := by unfold al; push_cast; rw [k1]; ring
  have a1 : (al p q 1 : ℂ) = 5 / 4 - (p : ℂ) ^ 2 := by unfold al; push_cast; rw [k1]; ring
  rw [ha] at hbc
  push_cast at hbc
  rw [a0, k1, k2] at hbc
  have hC : dot P R *ᵥ y = -(dot Q R *ᵥ y) := by
    have : dot Q R *ᵥ y + dot P R *ᵥ y = 0 := by linear_combination (norm := module) hbc
    exact eq_neg_of_add_eq_zero_right this
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, ha, mulVec_smul, h.cP, h.cQ, one_mulVec, smul_mul_assoc, one_mul, hC, a0, k1]
    at mab maT
  have e1 : I • ((-I) • triple P Q R *ᵥ y) = triple P Q R *ᵥ y := by rw [smul_smul]; simp
  rw [← mab] at e1
  rw [a1]
  linear_combination (norm := module) maT + e1

theorem step (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hr : 1 / 2 ≤ r) (ht : 1 / 2 ≤ t) {k : ℕ} {y : ι → ℂ} (hy : Z0 P Q R D y)
    (ha : dot P Q *ᵥ y = (al p q (lo p q r t + k) : ℂ) • y) : ∃ u m : ι → ℂ, triple P Q R *ᵥ y = u + m ∧
      dot P Q *ᵥ u = (al p q (lo p q r t + (k + 1 : ℕ)) : ℂ) • u ∧ (∀ k' : ℕ, k = k' + 1 → dot P Q *ᵥ m = (al p q (lo p q r t + k') : ℂ) • m) ∧
      (k = 0 → m = 0) ∧ Z0 P Q R D m ∧
      (1 ≤ k → nsq m = Fl (p + q) (r + t) ((p - q) ^ 2) ((r - t) ^ 2) (lo p q r t + k) * nsq y) := by
  have hlo : 0 ≤ lo p q r t := le_max_of_le_left (abs_nonneg _)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases (add_nonneg hlo hk).eq_or_lt with h0 | hl
  · have hk0 : k = 0 := by have : (k : ℝ) = 0 := by linarith
                           exact_mod_cast this
    have hl0 : lo p q r t = 0 := by linarith
    have z1 : |p - q| ≤ 0 := (le_max_left |p - q| |r - t|).trans (le_of_eq hl0)
    have z2 : |r - t| ≤ 0 := (le_max_right |p - q| |r - t|).trans (le_of_eq hl0)
    have y1 : p = q := sub_eq_zero.1 (abs_nonpos_iff.1 z1)
    have y2 : r = t := sub_eq_zero.1 (abs_nonpos_iff.1 z2)
    rw [← h0] at ha
    refine ⟨_, 0, (add_zero _).symm, ?_, by intro k' hk'; omega, fun _ => rfl, fun i => mulVec_zero _, by intro hk'; omega⟩
    rw [h.elem0 (by rw [y1]) (by rw [y2]) hy ha, hl0, hk0]; norm_num
  · obtain ⟨x, m, hT, hx, hm, -, zm, hn⟩ := h.elem hl hy ha
    refine ⟨I • (((lo p q r t + k + 1) / 2 : ℝ) : ℂ) • x, (-(I * (((lo p q r t + k) / 2 : ℝ) : ℂ))) • m, by rw [hT]; module, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mulVec_smul, mulVec_smul, hx, show lo p q r t + ((k + 1 : ℕ) : ℝ) = lo p q r t + k + 1 by push_cast; ring]; module
    · intro k' hk'
      rw [mulVec_smul, hm, show lo p q r t + (k : ℝ) - 1 = lo p q r t + k' by rw [hk']; push_cast; ring, smul_comm]
    · intro hk0
      have : m = 0 := by
        by_contra hne
        rw [hk0] at hm hl
        simp only [Nat.cast_zero, add_zero] at hm hl
        have n1 := pair_nonneg h.QP h.cP h.cQ h.sP h.sQ hm hne
        have n2 : 0 ≤ lo p q r t - 1 := by
          rw [sub_add_cancel] at n1; exact nonneg_of_mul_nonneg_left n1 hl
        have := (h.ok hp hq hr ht n2 hne zm hm).1
        linarith
      rw [this, smul_zero]
    · intro i; rw [mulVec_smul, zm, smul_zero]
    · intro hk1
      have h1 : (1 : ℝ) ≤ lo p q r t + k := by have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
                                               linarith
      set l := lo p q r t + (k : ℝ)
      have hd : 4 * l ^ 2 - 1 ≠ 0 := by nlinarith
      rw [nsq_smul, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
      unfold Fl; unfold GG at hn
      rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (by norm_num) hd)]
      linear_combination (-1 : ℝ) * hn

/-- the pair spins that occur are `lo, lo+1, lo+2, …` -/
theorem nat_steps (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hr : 1 / 2 ≤ r) (ht : 1 / 2 ≤ t) : ∀ n : ℕ, ∀ l : ℝ, 0 ≤ l → l ≤ n → ∀ y : ι → ℂ, y ≠ 0 →
    Z0 P Q R D y → dot P Q *ᵥ y = (al p q l : ℂ) • y → ∃ k : ℕ, l = lo p q r t + k := by
  have hlo : 0 ≤ lo p q r t := le_max_of_le_left (abs_nonneg _)
  intro n
  induction n with
  | zero =>
    intro l h0 h1 y hy0 hy ha
    have hl : l = 0 := le_antisymm (by simpa using h1) h0
    have := (h.ok hp hq hr ht h0 hy0 hy ha).1
    exact ⟨0, by rw [hl] at this ⊢; push_cast; linarith⟩
  | succ n ih =>
    intro l h0 h1 y hy0 hy ha
    obtain ⟨o1, o2⟩ := h.ok hp hq hr ht h0 hy0 hy ha
    rcases o1.eq_or_lt with he | hlt
    · exact ⟨0, by rw [← he]; simp⟩
    have hl : 0 < l := by linarith
    obtain ⟨x, m, -, -, hm, -, zm, hn⟩ := h.elem hl hy ha
    have g1 : l < p + q := by have := o2.trans (min_le_left _ _); linarith
    have g2 : l < r + t := by have := o2.trans (min_le_right _ _); linarith
    have g3 : (p - q) ^ 2 < l ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hlt) (abs_nonneg _) two_ne_zero
    have g4 : (r - t) ^ 2 < l ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hlt) (abs_nonneg _) two_ne_zero
    have g5 : l ^ 2 < (p + q) ^ 2 := pow_lt_pow_left₀ g1 h0 two_ne_zero
    have g6 : l ^ 2 < (r + t) ^ 2 := pow_lt_pow_left₀ g2 h0 two_ne_zero
    have hG : 0 < GG p q r t l * nsq y := mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))) (nsq_pos hy0)
    have hm0 : m ≠ 0 := by
      intro h'
      rw [← hn, h'] at hG
      simp [nsq] at hG
    have n1 := pair_nonneg h.QP h.cP h.cQ h.sP h.sQ hm hm0
    have n2 : 0 ≤ l - 1 := by rw [sub_add_cancel] at n1; exact nonneg_of_mul_nonneg_left n1 hl
    obtain ⟨k, hk⟩ := ih (l - 1) n2 (by push_cast at h1; linarith) m hm0 zm hm
    exact ⟨k + 1, by push_cast; linarith⟩

end Quad

theorem rt4 {a b c : ℝ} (hc : 0 ≤ c) (h : a ≤ c ^ 4 * b) : √√a ≤ c * √√b := by
  have h1 : √a ≤ c ^ 2 * √b := by
    refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

theorem rt4_lc {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * c ≤ b ^ 2) : √√a * √√c ≤ √√b ^ 2 := by
  rw [Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul ha]
  refine (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)).trans (le_of_eq ?_)
  rw [Real.sqrt_sq hb]

/-- **Four edges have a gap.** `p, q, r, t` are the spins plus `1/2`, `hi = min(j_1+j_2, j_3+j_4) + 1`. Every non-zero eigenvalue of
`J_1·(J_2×J_3)` on vectors of total spin zero has modulus at least `hi/(16 √2)`. -/
theorem Quad.gap {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q R D : Fin 3 → Matrix ι ι ℂ} {p q r t : ℝ} (h : Quad P Q R D p q r t)
    (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hr : 1 / 2 ≤ r) (ht : 1 / 2 ≤ t) {v : ι → ℂ} (hv0 : v ≠ 0) (hv : Quad.Z0 P Q R D v) {lam : ℝ}
    (hlam : lam ≠ 0) (hT : triple P Q R *ᵥ v = (lam : ℂ) • v) : Quad.hi p q r t / (16 * √2) ≤ |lam| := by
  have sa := dot_herm h.sP h.sQ h.QP
  have sT := triple_herm h.sP h.sQ h.sR h.QP h.RP h.RQ
  have hl00 : 0 ≤ Quad.lo p q r t := le_max_of_le_left (abs_nonneg _)
  -- the components
  let W : ℕ → ι → ℂ := fun k => Pr (dot P Q) (al p q (Quad.lo p q r t + k)) *ᵥ v
  have WA : ∀ k, dot P Q *ᵥ W k = (al p q (Quad.lo p q r t + k) : ℂ) • W k := fun k => A_Pr sa _ v
  have PZ : ∀ x, Quad.Z0 P Q R D (Pr (dot P Q) x *ᵥ v) := fun x i => by
    rw [mulVec_mulVec, ← (Pr_comm sa (h.tot_a i).symm x).eq, ← mulVec_mulVec, hv i, mulVec_zero]
  have WZ : ∀ k, Quad.Z0 P Q R D (W k) := fun k => PZ _
  have ipW : ∀ (k : ℕ) (z : ι → ℂ), dot P Q *ᵥ z = (al p q (Quad.lo p q r t + k) : ℂ) • z → ip z v = ip z (W k) := fun k z hz => by
    change _ = ip z (Pr (dot P Q) _ *ᵥ v)
    rw [ip_mv (Pr_herm _ _), Pr_eig sa hz]
  have alne : ∀ k k' : ℕ, k < k' → al p q (Quad.lo p q r t + k) ≠ al p q (Quad.lo p q r t + k') := fun k k' hk => by
    have h1 : (k : ℝ) < k' := by exact_mod_cast hk
    have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h3 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    unfold al; intro h'
    nlinarith [mul_pos (sub_pos.2 h1) (by linarith : 0 < Quad.lo p q r t + k + (Quad.lo p q r t + k') + 1)]
  choose U Dn hUD hU hDn hD0 hDZ hDnorm using fun k => h.step hp hq hr ht (WZ k) (WA k)
  -- `λ ⟨y, W k⟩ = ⟨y, D (k+1)⟩ + ⟨y₋, W (k-1)⟩`
  have key : ∀ (k : ℕ) (y : ι → ℂ), Quad.Z0 P Q R D y → dot P Q *ᵥ y = (al p q (Quad.lo p q r t + k) : ℂ) • y → ∃ m : ι → ℂ, (k = 0 → m = 0) ∧
      (1 ≤ k → nsq m = Fl (p + q) (r + t) ((p - q) ^ 2) ((r - t) ^ 2) (Quad.lo p q r t + k) * nsq y) ∧
      (triple P Q R *ᵥ y = triple P Q R *ᵥ W k → m = Dn k) ∧ (lam : ℂ) * ip y (W k) = ip y (Dn (k + 1)) + ip m (W (k - 1)) := by
    intro k y hy ha
    obtain ⟨u, m, e, hu, hm, hm0, -, hmn⟩ := h.step hp hq hr ht hy ha
    refine ⟨m, hm0, hmn, ?_, ?_⟩
    · intro he
      rcases k with _ | k
      · rw [hm0 rfl, hD0 0 rfl]
      · have e2 : u + m = U (k + 1) + Dn (k + 1) := by rw [← e, he, hUD]
        have e3 : m - Dn (k + 1) = U (k + 1) - u := by linear_combination (norm := module) e2
        have f1 : dot P Q *ᵥ (m - Dn (k + 1)) = (al p q (Quad.lo p q r t + k) : ℂ) • (m - Dn (k + 1)) := by rw [mulVec_sub, hm k rfl, hDn (k + 1) k rfl, smul_sub]
        have f2 : dot P Q *ᵥ (m - Dn (k + 1)) = (al p q (Quad.lo p q r t + (k + 1 + 1 : ℕ)) : ℂ) • (m - Dn (k + 1)) := by rw [e3, mulVec_sub, hU, hu, smul_sub]
        have f3 := ip_orth sa f1 f2 (alne _ _ (by omega))
        rw [ip_self] at f3
        exact sub_eq_zero.1 (nsq_zero_iff (by exact_mod_cast f3))
    · have a1 : ip (triple P Q R *ᵥ y) v = (lam : ℂ) * ip y (W k) := by rw [← ip_mv sT, hT, ip_smul, ipW k y ha]
      have a2 : ip u v = ip y (Dn (k + 1)) := by
        rw [ipW (k + 1) u hu]
        have b1 : ip (triple P Q R *ᵥ y) (W (k + 1)) = ip u (W (k + 1)) + ip m (W (k + 1)) := by rw [e, add_ip]
        have b2 : ip m (W (k + 1)) = 0 := by
          rcases k with _ | k
          · rw [hm0 rfl]; simp [ip]
          · exact ip_orth sa (hm k rfl) (WA _) (alne _ _ (by omega))
        have b3 : ip (triple P Q R *ᵥ y) (W (k + 1)) = ip y (U (k + 1)) + ip y (Dn (k + 1)) := by rw [← ip_mv sT, hUD, ip_add]
        have b4 : ip y (U (k + 1)) = 0 := ip_orth sa ha (hU _) (alne _ _ (by omega))
        rw [b2, add_zero] at b1; rw [b4, zero_add] at b3
        rw [← b1, b3]
      have a3 : ip m v = ip m (W (k - 1)) := by
        rcases k with _ | k
        · rw [hm0 rfl]; simp [ip]
        · exact ipW k m (hm k rfl)
      rw [← a1, e, add_ip, a2, a3]
  -- which components are not zero
  have hW : ∀ k, W k ≠ 0 → Quad.lo p q r t + k + 1 ≤ Quad.hi p q r t := fun k hk => (h.ok hp hq hr ht (add_nonneg hl00 (Nat.cast_nonneg _)) hk (WZ k) (WA k)).2
  obtain ⟨k0, hk0⟩ : ∃ k, W k ≠ 0 := by
    obtain ⟨x, hx⟩ := Pr_exists sa hv0
    have hxa := A_Pr sa x v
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
    obtain ⟨n, hn⟩ := exists_nat_ge ((√(1 + 4 * tau) - 1) / 2)
    obtain ⟨k, hk⟩ := h.nat_steps hp hq hr ht n _ (by linarith) hn _ hx (PZ x) (by rw [hxa, ← hxl])
    refine ⟨k, ?_⟩
    change Pr (dot P Q) (al p q (Quad.lo p q r t + k)) *ᵥ v ≠ 0
    rw [← hk, ← hxl]; exact hx
  have hLl : 0 ≤ Quad.hi p q r t - Quad.lo p q r t := by have := hW k0 hk0; have : (0 : ℝ) ≤ k0 := Nat.cast_nonneg _; linarith
  set K := ⌊Quad.hi p q r t - Quad.lo p q r t⌋₊ with hK
  have hKL : (K : ℝ) ≤ Quad.hi p q r t - Quad.lo p q r t := Nat.floor_le hLl
  have hWK : ∀ k, K ≤ k → W k = 0 := fun k hk => by
    by_contra hne
    have h1 := hW k hne
    have : k + 1 ≤ K := Nat.le_floor (by push_cast; linarith)
    omega
  -- the bonds
  let F : ℕ → ℝ := fun k => Fl (p + q) (r + t) ((p - q) ^ 2) ((r - t) ^ 2) (Quad.lo p q r t + k)
  have Fs : ∀ k, F (k + 1) = Fl (p + q) (r + t) ((p - q) ^ 2) ((r - t) ^ 2) (Quad.lo p q r t + k + 1) := fun k => by
    change Fl _ _ _ _ (Quad.lo p q r t + ((k + 1 : ℕ) : ℝ)) = _
    congr 1; push_cast; ring
  have e1 : Quad.hi p q r t ≤ p + q := min_le_left _ _
  have e2 : Quad.hi p q r t ≤ r + t := min_le_right _ _
  have e3 : (p - q) ^ 2 ≤ Quad.lo p q r t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have e4 : (r - t) ^ 2 ≤ Quad.lo p q r t ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have L0 : 0 < Quad.hi p q r t := lt_min (by linarith) (by linarith)
  have cast1 : ∀ k : ℕ, 1 ≤ k → Quad.lo p q r t + 1 ≤ Quad.lo p q r t + (k : ℝ) := fun k hk => by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have cast2 : ∀ k j : ℕ, k + j ≤ K → Quad.lo p q r t + (k : ℝ) + j ≤ Quad.hi p q r t := fun k j hk => by
    have : (k : ℝ) + j ≤ K := by exact_mod_cast hk
    linarith
  have size : ∀ k, 1 ≤ k → k < K → (Quad.hi p q r t / 8 * ((k : ℝ) * (Quad.hi p q r t - Quad.lo p q r t - k))) ^ 2 ≤ F k := fun k h1 h2 => by
    have := Fl_size e1 e2 e3 e4 hl00 (cast1 k h1) (l := Quad.lo p q r t + k) (by have := cast2 k 1 (by omega); push_cast at this; linarith)
    refine le_trans (le_of_eq ?_) this; ring
  have nn : ∀ k, 1 ≤ k → k < K → 0 < Quad.hi p q r t / 8 * ((k : ℝ) * (Quad.hi p q r t - Quad.lo p q r t - k)) := fun k h1 h2 => by
    have a : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have b := cast2 k 1 (by omega)
    push_cast at b
    exact mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
  have Fpos : ∀ k, 1 ≤ k → k < K → 0 < F k := fun k h1 h2 => lt_of_lt_of_le (pow_pos (nn k h1 h2) 2) (size k h1 h2)
  have be2 : ∀ k, √√(F k) ^ 2 = √(F k) := fun k => Real.sq_sqrt (Real.sqrt_nonneg _)
  -- the recursion
  have rec1 : ∀ k, k + 1 < K → √(F (k + 1)) * √(nsq (W (k + 1))) ≤ |lam| * √(nsq (W k)) + (if k = 0 then 0 else √(F k) * √(nsq (W (k - 1)))) := by
    intro k hk
    have g1 : √(nsq (Dn (k + 1))) = √(F (k + 1)) * √(nsq (W (k + 1))) := by
      rw [hDnorm (k + 1) (by omega)]; exact Real.sqrt_mul (Fpos (k + 1) (by omega) hk).le _
    rw [← g1]
    obtain ⟨m, m0, m1, -, me⟩ := key k (Dn (k + 1)) (hDZ _) (hDn (k + 1) k rfl)
    rw [ip_self] at me
    have g2 : nsq (Dn (k + 1)) ≤ |lam| * (√(nsq (Dn (k + 1))) * √(nsq (W k))) + √(nsq m) * √(nsq (W (k - 1))) := by
      have : (nsq (Dn (k + 1)) : ℂ) = (lam : ℂ) * ip (Dn (k + 1)) (W k) - ip m (W (k - 1)) := by rw [me]; ring
      have h2 := congrArg norm this
      rw [Complex.norm_real, Real.norm_of_nonneg (nsq_nonneg _)] at h2
      refine h2.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ (ip_le _ _)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ip_le _ _) (abs_nonneg _)
    have g3 : √(nsq m) * √(nsq (W (k - 1))) = √(nsq (Dn (k + 1))) * (if k = 0 then 0 else √(F k) * √(nsq (W (k - 1)))) := by
      split_ifs with hk0
      · rw [m0 hk0]; simp [nsq]
      · rw [m1 (by omega)]
        change √(F k * nsq (Dn (k + 1))) * √(nsq (W (k - 1))) = _
        rw [Real.sqrt_mul (Fpos k (by omega) (by omega)).le]; ring
    rw [g3] at g2
    rcases (Real.sqrt_nonneg (nsq (Dn (k + 1)))).eq_or_lt with h0 | hpos
    · rw [← h0]
      refine add_nonneg (by positivity) ?_
      split_ifs <;> positivity
    · refine le_of_mul_le_mul_left ?_ hpos
      rw [Real.mul_self_sqrt (nsq_nonneg _)]
      linarith
  have rec2 : ∀ k, lam * nsq (W k) = (ip (Dn (k + 1)) (W k)).re + (ip (Dn k) (W (k - 1))).re := by
    intro k
    obtain ⟨m, -, -, m2, me⟩ := key k (W k) (WZ k) (WA k)
    rw [m2 rfl, ip_self] at me
    have := congrArg Complex.re me
    rw [← ofReal_mul, ofReal_re, add_re, ip_star (Dn (k + 1)) (W k)] at this
    exact this
  have sqn : ∀ k, √(nsq (W k)) ^ 2 = nsq (W k) := fun k => Real.sq_sqrt (nsq_nonneg _)
  refine path_bound (K := K) (n := fun k => √(nsq (W k))) (R := fun k => (ip (Dn k) (W (k - 1))).re) (be := fun k => √√(F k)) L0 hlam
    (fun k => Real.sqrt_nonneg _) (fun k hk => by change √(nsq (W k)) = 0; rw [hWK k hk]; simp [nsq]) (fun k hk => ?_) ?_ ?_ ⟨k0, (Real.sqrt_pos.2 (nsq_pos hk0)).ne'⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 := ip_star (W (k - 1)) (Dn k)
    rcases Nat.eq_zero_or_pos k with hz | hkp
    · change (ip (Dn k) _).re = 0
      rw [hD0 k hz]; simp [ip]
    · have : nsq (Dn k) = 0 := by rw [hDnorm k hkp, hWK k hk]; simp [nsq]
      change (ip (Dn k) _).re = 0
      rw [nsq_zero_iff this]; simp [ip]
  · change lam * √(nsq (W 0)) ^ 2 = _
    have z : (ip (0 : ι → ℂ) (W (0 - 1))).re = 0 := by simp [ip]
    rw [sqn, rec2 0, hD0 0 rfl, z, add_zero]
  · intro k
    change lam * √(nsq (W (k + 1))) ^ 2 = _
    rw [sqn, rec2 (k + 1)]; rfl
  · intro hK1
    have := rec1 0 hK1
    rw [if_pos rfl, add_zero] at this
    change √√(F 1) ^ 2 * _ ≤ _
    rw [be2]; exact this
  · intro k hk
    have := rec1 (k + 1) hk
    rw [if_neg (by omega)] at this
    change √√(F (k + 2)) ^ 2 * _ ≤ _ + √√(F (k + 1)) ^ 2 * _
    rw [be2, be2]; exact this
  · exact fun k h1 h2 => Real.sqrt_pos.2 (Real.sqrt_pos.2 (Fpos k h1 h2))
  · intro k h1 h2
    change _ ≤ √√(F k) ^ 2
    rw [be2]
    refine le_trans ?_ (Real.le_sqrt_of_sq_le (size k h1 h2))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (by linarith)
  · intro k h1 h2
    refine rt4 (by norm_num) ?_
    have := Fl_up e1 e2 e3 e4 hl00 (cast1 k h1) (by have := cast2 k 2 (by omega); push_cast at this; linarith)
    rw [Fs]
    exact this.trans (le_of_eq (by change 16 * F k = 2 ^ 4 * F k; norm_num))
  · intro k h1 h2
    refine rt4 (Real.sqrt_nonneg _) ?_
    have := Fl_dn e1 e2 e3 e4 hl00 (sq_nonneg _) (sq_nonneg _) (cast1 k h1) (by have := cast2 k 2 (by omega); push_cast at this; linarith)
    rw [Fs, show √2 ^ 4 = (4 : ℝ) by
      rw [show √2 ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num]
    exact this
  · intro k h1 h2
    refine rt4_lc (Fpos (k + 2) (by omega) h2).le (Fpos (k + 1) (by omega) (by omega)).le ?_
    have := Fl_lc e1 e2 e3 e4 hl00 (sq_nonneg _) (sq_nonneg _) (l := Quad.lo p q r t + ((k + 1 : ℕ) : ℝ))
      (by have : (1 : ℝ) ≤ k := by exact_mod_cast h1
          push_cast; linarith) (by have := cast2 k 3 (by omega); push_cast at this ⊢; linarith)
    change Fl _ _ _ _ (Quad.lo p q r t + ((k + 2 : ℕ) : ℝ)) * Fl _ _ _ _ (Quad.lo p q r t + (k : ℝ)) ≤ _
    rw [show Quad.lo p q r t + ((k + 2 : ℕ) : ℝ) = Quad.lo p q r t + ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      show Quad.lo p q r t + (k : ℝ) = Quad.lo p q r t + ((k + 1 : ℕ) : ℝ) - 1 by push_cast; ring]
    exact this

end QGVol
#print axioms QGVol.Quad.gap
