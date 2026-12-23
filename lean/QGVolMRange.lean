import QGVolMElem

/-! # The spin `l` of a pair lies between `|j_1-j_2|` and `j_1+j_2`, from Hermitian matrices only -/

namespace QGVol
open Complex Matrix Finset

section ring
variable {R : Type*} [Ring R] [Algebra ℂ R] {P Q : Fin 3 → R} (hP : Su2 P) (hQ : Su2 Q) (hc : ∀ i j, Q i * P j = P j * Q i)
include hP hQ hc

/-- double commutator of `J_1·J_2` with `J_1 - J_2` -/
theorem nn_rel (i : Fin 3) : dot P Q * (dot P Q * (P i - Q i)) - (2 : ℂ) • (dot P Q * ((P i - Q i) * dot P Q)) + (P i - Q i) * (dot P Q * dot P Q)
    = dot P Q * (P i - Q i) + (P i - Q i) * dot P Q + (dot P P + dot Q Q) * (P i - Q i) - (dot P P - dot Q Q) * (P i + Q i) := by
  have hc' : ∀ i j x, Q i * (P j * x) = P j * (Q i * x) := fun i j x => swap' (hc i j) x
  have e10 := hQ.e10; have e21 := hQ.e21; have e20 := hQ.e20
  have d10 := hP.e10; have d21 := hP.e21; have d20 := hP.e20
  have f10 := hQ.f10; have f21 := hQ.f21; have f20 := hQ.f20
  have g10 := hP.f10; have g21 := hP.f21; have g20 := hP.f20
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, dot, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, hc, hc', e10, e21, e20,
      d10, d21, d20, f10, f21, f20, g10, g21, g20, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
    msI

omit hP hQ in
theorem nn_sq : (P 0 - Q 0) * (P 0 - Q 0) + (P 1 - Q 1) * (P 1 - Q 1) + (P 2 - Q 2) * (P 2 - Q 2) = dot P P + dot Q Q - (2 : ℂ) • dot P Q := by
  simp only [dot, mul_sub, sub_mul, hc]; module

omit hP hQ in
theorem ll_sq : (P 0 + Q 0) * (P 0 + Q 0) + (P 1 + Q 1) * (P 1 + Q 1) + (P 2 + Q 2) * (P 2 + Q 2) = dot P P + dot Q Q + (2 : ℂ) • dot P Q := by
  simp only [dot, mul_add, add_mul, hc]; module

theorem nn_com : (P 0 - Q 0) * (dot P Q * (P 0 - Q 0)) - (P 0 - Q 0) * ((P 0 - Q 0) * dot P Q)
    + ((P 1 - Q 1) * (dot P Q * (P 1 - Q 1)) - (P 1 - Q 1) * ((P 1 - Q 1) * dot P Q))
    + ((P 2 - Q 2) * (dot P Q * (P 2 - Q 2)) - (P 2 - Q 2) * ((P 2 - Q 2) * dot P Q)) = (-4 : ℂ) • dot P Q := by
  have hc' : ∀ i j x, Q i * (P j * x) = P j * (Q i * x) := fun i j x => swap' (hc i j) x
  have e10 := hQ.e10; have e21 := hQ.e21; have e20 := hQ.e20
  have d10 := hP.e10; have d21 := hP.e21; have d20 := hP.e20
  have f10 := hQ.f10; have f21 := hQ.f21; have f20 := hQ.f20
  have g10 := hP.f10; have g21 := hP.f21; have g20 := hP.f20
  simp only [dot, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, hc, hc', e10, e21, e20, d10, d21, d20, f10, f21, f20, g10, g21, g20,
    mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
  msI
end ring

section pair
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Fin 3 → Matrix ι ι ℂ} {p q : ℝ} (hP : Su2 P) (hQ : Su2 Q)
  (hc : ∀ i j, Q i * P j = P j * Q i) (cP : dot P P = ((p : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ))
  (cQ : dot Q Q = ((q : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)) (sP : ∀ a, (P a)ᴴ = P a) (sQ : ∀ a, (Q a)ᴴ = Q a)
  {l : ℝ} {v : ι → ℂ} (ha : dot P Q *ᵥ v = (al p q l : ℂ) • v)
include hc cP cQ sP sQ ha

/-- `(J_1+J_2)² = l(l+1)`, written with norms -/
theorem pair_sq : nsq ((P 0 + Q 0) *ᵥ v) + nsq ((P 1 + Q 1) *ᵥ v) + nsq ((P 2 + Q 2) *ᵥ v) = l * (l + 1) * nsq v := by
  have sL : ∀ i, (P i + Q i)ᴴ = P i + Q i := fun i => by rw [conjTranspose_add, sP, sQ]
  have h := congrArg (fun X => ip v (X *ᵥ v)) (ll_sq hc)
  rw [cP, cQ] at h
  have e : ∀ i, ip v (((P i + Q i) * (P i + Q i)) *ᵥ v) = (nsq ((P i + Q i) *ᵥ v) : ℂ) := fun i => by
    rw [← mulVec_mulVec, ip_mv (sL i), ip_self]
  simp only [add_mulVec _ _ v, smul_mulVec, one_mulVec, ha, ip_add, ip_smul, ip_self] at h
  simp only [← add_mulVec, e] at h
  apply Complex.ofReal_injective
  push_cast
  rw [h, al]; push_cast; ring

theorem pair_nonneg (hv0 : v ≠ 0) : 0 ≤ l * (l + 1) := by
  have h := pair_sq hc cP cQ sP sQ ha
  have h1 := nsq_pos hv0
  have h2 : 0 ≤ l * (l + 1) * nsq v := by rw [← h]; exact add_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) (nsq_nonneg _)
  exact nonneg_of_mul_nonneg_left h2 h1

include hP hQ

theorem pair_range (hl : 0 < l) (hv0 : v ≠ 0) : 0 ≤ ((p + q) ^ 2 - l ^ 2) * (l ^ 2 - (p - q) ^ 2) ∧
    0 ≤ ((p + q) ^ 2 - (l + 1) ^ 2) * ((l + 1) ^ 2 - (p - q) ^ 2) := by
  have hsq := pair_sq hc cP cQ sP sQ ha
  set α := al p q l with hα
  have hl0 : l * (l + 1) ≠ 0 := by positivity
  obtain ⟨g, hg⟩ : ∃ g : ℝ, l * (l + 1) * g = p ^ 2 - q ^ 2 := ⟨(p ^ 2 - q ^ 2) / (l * (l + 1)), by field_simp⟩
  have hgc : (l : ℂ) * (l + 1) * g = (p : ℂ) ^ 2 - (q : ℂ) ^ 2 := by exact_mod_cast hg
  have hαr : α = (l * (l + 1) - p ^ 2 - q ^ 2 + 1 / 2) / 2 := by rw [hα, al]
  have e4 : ((l : ℂ) * (l + 1)) = 2 * α + (p : ℂ) ^ 2 + (q : ℂ) ^ 2 - 1 / 2 := by rw [hαr]; push_cast; ring
  have rr : ∀ i, dot P Q *ᵥ ((P i + Q i) *ᵥ v) = (α : ℂ) • ((P i + Q i) *ᵥ v) := fun i => by
    rw [mulVec_mulVec, ← (rot_dot hP hQ hc i).eq, ← mulVec_mulVec, ha, mulVec_smul]
  have per : ∀ i, ∃ x m : ι → ℂ, (P i - Q i) *ᵥ v = x + m + (g : ℂ) • ((P i + Q i) *ᵥ v) ∧ dot P Q *ᵥ x = ((α + l + 1 : ℝ) : ℂ) • x ∧
      dot P Q *ᵥ m = ((α - l : ℝ) : ℂ) • m := by
    intro i
    have h := congrArg (· *ᵥ v) (nn_rel hP hQ hc i)
    rw [cP, cQ] at h
    have hr : dot P Q *ᵥ ((g : ℂ) • ((P i + Q i) *ᵥ v)) = (α : ℂ) • ((g : ℂ) • ((P i + Q i) *ᵥ v)) := by rw [mulVec_smul, rr, smul_comm]
    generalize P i - Q i = n at h ⊢
    generalize P i + Q i = L at h hr ⊢
    simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, add_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec, ha, mulVec_smul] at h
    obtain ⟨x, m, h1, h2, h3, -⟩ := comps hl hr (u := n *ᵥ v) (by
      have e5 : ((l : ℂ) * (l + 1)) • ((g : ℂ) • (L *ᵥ v)) = ((p : ℂ) ^ 2 - (q : ℂ) ^ 2) • (L *ᵥ v) := by rw [smul_smul, hgc]
      rw [e5, e4]
      linear_combination (norm := module) h)
    exact ⟨x, m, h1, h2, h3⟩
  choose x m h1 h2 h3 using per
  have sa := dot_herm sP sQ hc
  have sN : ∀ i, (P i - Q i)ᴴ = P i - Q i := fun i => by rw [conjTranspose_sub, sP, sQ]
  have o1 : ∀ i, ip (x i) (m i) = 0 := fun i => ip_orth sa (h2 i) (h3 i) (by intro h'; linarith)
  have o2 : ∀ i, ip (m i) (x i) = 0 := fun i => ip_orth sa (h3 i) (h2 i) (by intro h'; linarith)
  have o3 : ∀ i, ip (x i) ((P i + Q i) *ᵥ v) = 0 := fun i => ip_orth sa (h2 i) (rr i) (by intro h'; linarith)
  have o4 : ∀ i, ip ((P i + Q i) *ᵥ v) (x i) = 0 := fun i => ip_orth sa (rr i) (h2 i) (by intro h'; linarith)
  have o5 : ∀ i, ip (m i) ((P i + Q i) *ᵥ v) = 0 := fun i => ip_orth sa (h3 i) (rr i) (by intro h'; linarith)
  have o6 : ∀ i, ip ((P i + Q i) *ᵥ v) (m i) = 0 := fun i => ip_orth sa (rr i) (h3 i) (by intro h'; linarith)
  have F1 : ∀ i, ip v (((P i - Q i) * (P i - Q i)) *ᵥ v) = ((nsq (x i) + nsq (m i) + g ^ 2 * nsq ((P i + Q i) *ᵥ v) : ℝ) : ℂ) := fun i => by
    rw [← mulVec_mulVec, ip_mv (sN i), h1 i]
    simp only [ip_add, add_ip, ip_smul, rsmul_ip, o1, o2, o3, o4, o5, o6]; simp only [ip_self]; push_cast; ring
  have F2 : ∀ i, ip v (((P i - Q i) * (dot P Q * (P i - Q i))) *ᵥ v) - ip v (((P i - Q i) * ((P i - Q i) * dot P Q)) *ᵥ v)
      = (((l + 1) * nsq (x i) - l * nsq (m i) : ℝ) : ℂ) := fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, mulVec_smul, mulVec_smul, ip_smul, ip_mv (sN i), ip_mv (sN i), h1 i]
    simp only [mulVec_add, mulVec_smul, h2 i, h3 i, rr i, ip_add, add_ip, ip_smul, rsmul_ip, o1, o2, o3, o4, o5, o6]; simp only [ip_self]; push_cast; ring
  have G1 := congrArg (fun X => ip v (X *ᵥ v)) (nn_sq hc)
  have G2 := congrArg (fun X => ip v (X *ᵥ v)) (nn_com hP hQ hc)
  rw [cP, cQ] at G1
  simp only [add_mulVec _ _ v, sub_mulVec _ _ v, ip_add, ip_sub, smul_mulVec, one_mulVec, ha, ip_smul] at G1
  rw [F1 0, F1 1, F1 2, ip_self] at G1
  simp only [add_mulVec _ _ v, sub_mulVec _ _ v, ip_add, ip_sub] at G2
  rw [F2 0, F2 1, F2 2, smul_mulVec, ha, ip_smul, ip_smul, ip_self] at G2
  have G1' : nsq (x 0) + nsq (m 0) + g ^ 2 * nsq ((P 0 + Q 0) *ᵥ v) + (nsq (x 1) + nsq (m 1) + g ^ 2 * nsq ((P 1 + Q 1) *ᵥ v))
      + (nsq (x 2) + nsq (m 2) + g ^ 2 * nsq ((P 2 + Q 2) *ᵥ v)) = (p ^ 2 + q ^ 2 - 1 / 2 - 2 * α) * nsq v := by
    apply Complex.ofReal_injective; push_cast at G1 ⊢; linear_combination G1
  have G2' : (l + 1) * nsq (x 0) - l * nsq (m 0) + ((l + 1) * nsq (x 1) - l * nsq (m 1)) + ((l + 1) * nsq (x 2) - l * nsq (m 2))
      = -4 * α * nsq v := by
    apply Complex.ofReal_injective; push_cast at G2 ⊢; linear_combination G2
  rw [hαr] at G1' G2'
  have X0 : 0 ≤ nsq (x 0) + nsq (x 1) + nsq (x 2) := add_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) (nsq_nonneg _)
  have M0 : 0 ≤ nsq (m 0) + nsq (m 1) + nsq (m 2) := add_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) (nsq_nonneg _)
  have hN := nsq_pos hv0
  have R1 : l * (2 * l + 1) * (nsq (m 0) + nsq (m 1) + nsq (m 2)) = ((p + q) ^ 2 - l ^ 2) * (l ^ 2 - (p - q) ^ 2) * nsq v := by
    linear_combination l * (l + 1) * G1' - l * G2' - l * (l + 1) * g ^ 2 * hsq + (-(nsq v) * l * (l + 1) * g - nsq v * (p - q) * (p + q)) * hg
  have R2 : (l + 1) * (2 * l + 1) * (nsq (x 0) + nsq (x 1) + nsq (x 2))
      = ((p + q) ^ 2 - (l + 1) ^ 2) * ((l + 1) ^ 2 - (p - q) ^ 2) * nsq v := by
    linear_combination l * (l + 1) * G1' + (l + 1) * G2' - l * (l + 1) * g ^ 2 * hsq + (-(nsq v) * l * (l + 1) * g - nsq v * (p - q) * (p + q)) * hg
  constructor
  · refine nonneg_of_mul_nonneg_left ?_ hN
    rw [← R1]; exact mul_nonneg (by positivity) M0
  · refine nonneg_of_mul_nonneg_left ?_ hN
    rw [← R2]; exact mul_nonneg (by positivity) X0

/-- **triangle inequality**: `|j_1 - j_2| ≤ l ≤ j_1 + j_2`; here `p = j_1 + 1/2`, `q = j_2 + 1/2` -/
theorem pair_ok (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hl : 0 ≤ l) (hv0 : v ≠ 0) : |p - q| ≤ l ∧ l + 1 ≤ p + q := by
  rcases hl.eq_or_lt with h0 | hl
  · subst h0
    have h := pair_sq hc cP cQ sP sQ ha
    rw [zero_mul, zero_mul] at h
    have z : ∀ i, (P i + Q i) *ᵥ v = 0 := by
      have a0 := nsq_nonneg ((P 0 + Q 0) *ᵥ v)
      have a1 := nsq_nonneg ((P 1 + Q 1) *ᵥ v)
      have a2 := nsq_nonneg ((P 2 + Q 2) *ᵥ v)
      intro i
      by_contra hne
      have := nsq_pos hne
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at this <;> linarith
    have e : ∀ i, P i *ᵥ v = -(Q i *ᵥ v) := fun i => by have := z i; rw [add_mulVec] at this; exact eq_neg_of_add_eq_zero_left this
    have e2 : dot P P *ᵥ v = -(dot P Q *ᵥ v) := by
      simp only [dot, add_mulVec _ _ v, ← mulVec_mulVec]
      rw [e 0, e 1, e 2]; simp only [mulVec_neg]; abel
    rw [cP, ha, smul_mulVec, one_mulVec, ← neg_smul] at e2
    have e3 := smul_left_injective ℂ hv0 e2
    have e4 : p ^ 2 - 1 / 4 = -al p q 0 := by apply Complex.ofReal_injective; push_cast; exact e3
    have e5 : (p - q) * (p + q) = 0 := by unfold al at e4; linear_combination 2 * e4
    have e6 : p - q = 0 := (mul_eq_zero.1 e5).resolve_right (by linarith)
    rw [e6, abs_zero]; exact ⟨le_rfl, by linarith⟩
  · obtain ⟨h1, h2⟩ := pair_range hP hQ hc cP cQ sP sQ ha hl hv0
    have hpq : (p - q) ^ 2 < (p + q) ^ 2 := by nlinarith
    have k1 : (p - q) ^ 2 ≤ l ^ 2 := by
      by_contra h
      have a1 : 0 < (p + q) ^ 2 - l ^ 2 := by linarith
      nlinarith [mul_pos a1 (by linarith : 0 < (p - q) ^ 2 - l ^ 2)]
    refine ⟨abs_le_of_sq_le_sq k1 hl.le, ?_⟩
    have k2 : (l + 1) ^ 2 ≤ (p + q) ^ 2 := by
      by_contra h
      have a1 : 0 < (l + 1) ^ 2 - (p - q) ^ 2 := by nlinarith
      nlinarith [mul_pos a1 (by linarith : 0 < (l + 1) ^ 2 - (p + q) ^ 2)]
    exact (abs_le_of_sq_le_sq' k2 (by linarith)).2
end pair
end QGVol
#print axioms QGVol.pair_ok
