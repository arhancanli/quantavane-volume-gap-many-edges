import QGVolMRed
import QGVolVol

/-! # Four edges, one of them with spin one half: a gap that grows with the spins

The other three spins are arbitrary. `d K` is twice the spin of edge `K`. -/

namespace QGVol
open Complex Matrix Finset

/-- three positive integers with even sum: the product in Heron's formula is `0`, negative, or at least `8 (P+Q+R)` -/
theorem heron_int {P Q R : ℤ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hR : 1 ≤ R) (he : 2 ∣ P + Q + R)
    (h : 0 < ((P + Q) ^ 2 - R ^ 2) * (R ^ 2 - (P - Q) ^ 2)) : 8 * (P + Q + R) ≤ ((P + Q) ^ 2 - R ^ 2) * (R ^ 2 - (P - Q) ^ 2) := by
  obtain ⟨k, hk⟩ := he
  obtain ⟨a, ha⟩ : ∃ a, a = k - R := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = k - P := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k - Q := ⟨_, rfl⟩
  have e : ((P + Q) ^ 2 - R ^ 2) * (R ^ 2 - (P - Q) ^ 2) = 16 * (k * (a * (b * c))) := by
    have h1 : P = a + c := by linarith
    have h2 : Q = a + b := by linarith
    have h3 : R = b + c := by linarith
    have h4 : k = a + b + c := by linarith
    rw [h1, h2, h3, h4]; ring
  rw [e] at h ⊢
  have hk0 : 0 < k := by linarith
  have h1 : 0 < a * (b * c) := (mul_pos_iff_of_pos_left hk0).1 (by linarith)
  have h2 : 1 ≤ a * (b * c) := h1
  nlinarith

section
variable {d : Fin 4 → ℕ} {v : Idx d → ℂ}

theorem inv4 (hv : Inv d v) (a : Fin 3) : (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) *ᵥ v = -(Jop d 3 a *ᵥ v) := by
  have := hv a
  rw [Fin.sum_univ_four, add_mulVec] at this
  rw [← add_assoc]; exact eq_neg_of_add_eq_zero_left this

/-- a gauge invariant vector exists only if the sum of the spins is an integer -/
theorem inv_even (hv0 : v ≠ 0) (hv : Inv d v) : 2 ∣ d 0 + d 1 + d 2 + d 3 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hv0
  have h := congrFun (hv 2) x
  have e : ∀ K, (Jop d K 2 *ᵥ v) x = ((d K : ℂ) / 2 - (x K : ℕ)) * v x := fun K => act_hz K v x
  rw [Fin.sum_univ_four, add_mulVec, add_mulVec, add_mulVec] at h
  simp only [Pi.add_apply, e, Pi.zero_apply, ← add_mul] at h
  have h2 := (mul_eq_zero.1 h).resolve_right hx
  refine ⟨x 0 + x 1 + x 2 + x 3, ?_⟩
  have : ((d 0 + d 1 + d 2 + d 3 : ℕ) : ℂ) = ((2 * (x 0 + x 1 + x 2 + x 3) : ℕ) : ℂ) := by push_cast; linear_combination 2 * h2
  exact_mod_cast this

/-- `(J_0·(J_1×J_2))²` is `Δ²`, `Δ` the area of the triangle with sides `j_1 + 1/2`, `j_2 + 1/2`, `j_3 + 1/2` -/
theorem four_sq (h0 : d 0 = 1) (hv : Inv d v) : triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ (triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ v)
    = (((((d 1 : ℂ) + 1) / 2 + ((d 2 : ℂ) + 1) / 2) ^ 2 - (((d 3 : ℂ) + 1) / 2) ^ 2)
      * ((((d 3 : ℂ) + 1) / 2) ^ 2 - (((d 1 : ℂ) + 1) / 2 - ((d 2 : ℂ) + 1) / 2) ^ 2) / 16) • v := by
  refine triangle (Jop_half d h0) (Jop_su2 d 1) (Jop_su2 d 2) (Jop_comm d (by decide)) (Jop_comm d (by decide)) (Jop_comm d (by decide))
    (by rw [Jop_cas, smul_mulVec, one_mulVec]) (by rw [Jop_cas, smul_mulVec, one_mulVec]) ?_
  have c : ∀ a, (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) * Jop d 3 a = Jop d 3 a * (Jop d 0 a + (Jop d 1 a + Jop d 2 a)) := fun a => by
    simp only [mul_add, add_mul, Jop_comm d (show (0 : Fin 4) ≠ 3 by decide), Jop_comm d (show (1 : Fin 4) ≠ 3 by decide),
      Jop_comm d (show (2 : Fin 4) ≠ 3 by decide)]
  have f : ∀ a, ((Jop d 0 a + (Jop d 1 a + Jop d 2 a)) * (Jop d 0 a + (Jop d 1 a + Jop d 2 a))) *ᵥ v = (Jop d 3 a * Jop d 3 a) *ᵥ v :=
    fun a => by
      rw [← mulVec_mulVec, inv4 hv, mulVec_neg, mulVec_mulVec, c, ← mulVec_mulVec, inv4 hv, mulVec_neg, neg_neg, mulVec_mulVec]
  have g : dot (Jop d 3) (Jop d 3) *ᵥ v = ((((d 3 : ℂ) + 1) / 2) ^ 2 - 1 / 4) • v := by rw [Jop_cas, smul_mulVec, one_mulVec]
  rw [← g]
  simp only [dot, add_mulVec _ _ v, f]

/-- every non-zero eigenvalue `l` of `J_0·(J_1×J_2)` satisfies `l² ≥ (2 j_1 + 2 j_2 + 2 j_3 + 3)/32` -/
theorem four_half (h0 : d 0 = 1) (hv0 : v ≠ 0) (hv : Inv d v) {l : ℝ} (hl : l ≠ 0)
    (h : triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ v = (l : ℂ) • v) : ((d 1 : ℝ) + d 2 + d 3 + 3) / 32 ≤ l ^ 2 := by
  have h2 := four_sq h0 hv
  rw [h, mulVec_smul, h, smul_smul] at h2
  have h3 := smul_left_injective ℂ hv0 h2
  have h4 : 256 * l ^ 2 = ((((d 1 : ℝ) + 1) + (d 2 + 1)) ^ 2 - ((d 3 : ℝ) + 1) ^ 2) * (((d 3 : ℝ) + 1) ^ 2 - (((d 1 : ℝ) + 1) - (d 2 + 1)) ^ 2) := by
    apply Complex.ofReal_injective
    push_cast
    linear_combination 256 * h3
  have h5 : 0 < l ^ 2 := by positivity
  have he := inv_even hv0 hv
  rw [h0] at he
  have key := heron_int (P := (d 1 : ℤ) + 1) (Q := (d 2 : ℤ) + 1) (R := (d 3 : ℤ) + 1) (by omega) (by omega) (by omega) (by omega)
    (by have : (0 : ℝ) < 256 * l ^ 2 := by positivity
        rw [h4] at this; exact_mod_cast this)
  have key' : 8 * (((d 1 : ℝ) + 1) + (d 2 + 1) + (d 3 + 1)) ≤ 256 * l ^ 2 := by rw [h4]; exact_mod_cast key
  linarith

/-- at four edges `Q = τ J_0·(J_1×J_2)` on gauge invariant vectors, `τ = ε(012) - ε(013) + ε(023) - ε(123)` -/
theorem Q_four (t : Fin 4 → Fin 3 → ℝ) (hv : Inv d v) : Qop t d *ᵥ v
    = ((eps t 0 1 2 - eps t 0 1 3 + eps t 0 2 3 - eps t 1 2 3 : ℝ) : ℂ) • triple (Jop d 0) (Jop d 1) (Jop d 2) *ᵥ v := by
  have Z : ∀ K L : Fin 4, K ≠ L → triple (Jop d K) (Jop d L) (Jop d 0) *ᵥ v + triple (Jop d K) (Jop d L) (Jop d 1) *ᵥ v
      + triple (Jop d K) (Jop d L) (Jop d 2) *ᵥ v + triple (Jop d K) (Jop d L) (Jop d 3) *ᵥ v
      - (triple (Jop d K) (Jop d L) (Jop d K) *ᵥ v + triple (Jop d K) (Jop d L) (Jop d L) *ᵥ v) = 0 := by
    intro K L h
    have h1 := triple_kill (Jop d K) (Jop d L) (fun a => ∑ M, Jop d M a) hv
    rw [triple_sum, Fin.sum_univ_four] at h1
    have h2 := congrArg (· *ᵥ v) (triple_self (Jop_su2 d K) (Jop_su2 d L) (Jop_comm d h.symm))
    simp only [add_mulVec, zero_mulVec] at h1 h2
    rw [h1, h2, sub_zero]
  have z01 := Z 0 1 (by decide)
  have z02 := Z 0 2 (by decide)
  have z12 := Z 1 2 (by decide)
  rw [triple_swap (A := Jop d 0) (B := Jop d 1) (C := Jop d 2) (Jop_comm d (by decide)), neg_mulVec] at z02
  rw [triple_cyc (A := Jop d 0) (B := Jop d 1) (C := Jop d 2) (Jop_comm d (by decide)) (Jop_comm d (by decide))] at z12
  have e : Qop t d = ((eps t 0 1 2 : ℝ) : ℂ) • triple (Jop d 0) (Jop d 1) (Jop d 2) + ((eps t 0 1 3 : ℝ) : ℂ) • triple (Jop d 0) (Jop d 1) (Jop d 3)
      + (((eps t 0 2 3 : ℝ) : ℂ) • triple (Jop d 0) (Jop d 2) (Jop d 3) + ((eps t 1 2 3 : ℝ) : ℂ) • triple (Jop d 1) (Jop d 2) (Jop d 3)) := by
    unfold Qop
    simp (decide := true) only [Fin.sum_univ_four, if_true, if_false, add_zero, zero_add, add_assoc]
  rw [e]
  simp only [add_mulVec, smul_mulVec]
  push_cast
  linear_combination (norm := module) ((eps t 0 1 3 : ℝ) : ℂ) • z01 + ((eps t 0 2 3 : ℝ) : ℂ) • z02 + ((eps t 1 2 3 : ℝ) : ℂ) • z12

theorem eps_pm {N : ℕ} {t : Fin N → Fin 3 → ℝ} {K L O : Fin N} (h : Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0) :
    eps t K L O = 1 ∨ eps t K L O = -1 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inr (eps_neg h)
  · exact Or.inl (eps_pos h)

/-- **A gap at four edges when one spin is `1/2`.** At every four-valent vertex in general position, with spin `1/2` on edge `0` and arbitrary
spins `j_1, j_2, j_3` on the others, every non-zero eigenvalue `x` of `Q` on gauge invariant vectors satisfies `x² ≥ (2 j_1 + 2 j_2 + 2 j_3 + 3)/8` -/
theorem gap_four_half (t : Fin 4 → Fin 3 → ℝ) (hgp : ∀ K L O : Fin 4, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0)
    (h0 : d 0 = 1) (hv0 : v ≠ 0) (hv : Inv d v) {x : ℝ} (hx : x ≠ 0) (h : Qop t d *ᵥ v = (x : ℂ) • v) :
    ((d 1 : ℝ) + d 2 + d 3 + 3) / 8 ≤ x ^ 2 := by
  rw [Q_four t hv] at h
  set τ := eps t 0 1 2 - eps t 0 1 3 + eps t 0 2 3 - eps t 1 2 3 with hτ
  have hτ0 : τ ≠ 0 := by
    intro h1
    rw [h1, ofReal_zero, zero_smul] at h
    exact (smul_ne_zero (by exact_mod_cast hx) hv0) h.symm
  have hτ2 : 4 ≤ τ ^ 2 := by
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
  have h3 := four_half h0 hv0 hv (div_ne_zero hx hτ0) h2
  rw [div_pow, le_div_iff₀ (by positivity)] at h3
  have : (0 : ℝ) ≤ ((d 1 : ℝ) + d 2 + d 3 + 3) / 32 := by positivity
  nlinarith
end

end QGVol
#print axioms QGVol.gap_four_half
