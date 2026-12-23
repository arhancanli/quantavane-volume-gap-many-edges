import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Real analysis for four edges: the matrix elements and the smallest singular value of a path -/

namespace QGVol
open Finset

/-- the square of the matrix element between `l-1` and `l`: `s, s'` are `j_1+j_2+1, j_3+j_4+1` and `D, D'` are `(j_1-j_2)², (j_3-j_4)²` -/
noncomputable def Fl (s s' D D' l : ℝ) : ℝ := (s ^ 2 - l ^ 2) * (l ^ 2 - D) * ((s' ^ 2 - l ^ 2) * (l ^ 2 - D')) / (16 * (4 * l ^ 2 - 1))

theorem dn_comb {a b c d e a' b' c' d' e' : ℝ} (h : a * b * (c * d * e') ≤ 2 * a' * (2 * b') * (c' * d' * e)) :
    a * c * (b * d) * (16 * e') ≤ 4 * (a' * c' * (b' * d')) * (16 * e) := by linarith
theorem lc_swap (a c b d a' c' b' d' : ℝ) : a * c * (b * d) * (a' * c' * (b' * d')) = a * a' * (b * b') * (c * c' * (d * d')) := by ring
theorem lc_sq (a c b d : ℝ) : (a * c * (b * d)) ^ 2 = a ^ 2 * b ^ 2 * (c * d) ^ 2 := by ring

section
variable {s s' D D' L l0 : ℝ} (hs : L ≤ s) (hs' : L ≤ s') (hD : D ≤ l0 ^ 2) (hD' : D' ≤ l0 ^ 2) (h0 : 0 ≤ l0) (d0 : 0 ≤ D) (d0' : 0 ≤ D')
include hs hs' hD hD' h0

theorem Fl_size {l : ℝ} (h1 : l0 + 1 ≤ l) (h2 : l < L) : (L / 8 * ((l - l0) * (L - l))) ^ 2 ≤ Fl s s' D D' l := by
  have hl : 1 ≤ l := by linarith
  have a1 : L * (L - l) ≤ s ^ 2 - l ^ 2 := by nlinarith
  have a2 : L * (L - l) ≤ s' ^ 2 - l ^ 2 := by nlinarith
  have a3 : l * (l - l0) ≤ l ^ 2 - D := by nlinarith
  have a4 : l * (l - l0) ≤ l ^ 2 - D' := by nlinarith
  have b1 : 0 ≤ L * (L - l) := mul_nonneg (by linarith) (by linarith)
  have b2 : 0 ≤ l * (l - l0) := mul_nonneg (by linarith) (by linarith)
  have c := mul_le_mul (mul_le_mul a1 a3 b2 (b1.trans a1)) (mul_le_mul a2 a4 b2 (b1.trans a2)) (mul_nonneg b1 b2)
    (mul_nonneg (b1.trans a1) (b2.trans a3))
  have hden : 0 < 16 * (4 * l ^ 2 - 1) := by nlinarith
  unfold Fl
  rw [le_div_iff₀ hden]
  refine le_trans ?_ c
  have : (L / 8 * ((l - l0) * (L - l))) ^ 2 * (16 * (4 * l ^ 2 - 1))
      = L * (L - l) * (l * (l - l0)) * (L * (L - l) * (l * (l - l0))) - (L * ((l - l0) * (L - l))) ^ 2 / 4 := by ring
  rw [this]; linarith [sq_nonneg (L * ((l - l0) * (L - l)))]

theorem Fl_up {l : ℝ} (h1 : l0 + 1 ≤ l) (h2 : l + 1 < L) : Fl s s' D D' (l + 1) ≤ 16 * Fl s s' D D' l := by
  have hl : 1 ≤ l := by linarith
  have hx : l0 ^ 2 ≤ (l - 1) ^ 2 := by nlinarith
  have a1 : s ^ 2 - (l + 1) ^ 2 ≤ s ^ 2 - l ^ 2 := by nlinarith
  have a2 : s' ^ 2 - (l + 1) ^ 2 ≤ s' ^ 2 - l ^ 2 := by nlinarith
  have a3 : (l + 1) ^ 2 - D ≤ 4 * (l ^ 2 - D) := by nlinarith
  have a4 : (l + 1) ^ 2 - D' ≤ 4 * (l ^ 2 - D') := by nlinarith
  have b1 : 0 ≤ s ^ 2 - (l + 1) ^ 2 := by nlinarith
  have b2 : 0 ≤ s' ^ 2 - (l + 1) ^ 2 := by nlinarith
  have b3 : 0 ≤ (l + 1) ^ 2 - D := by nlinarith
  have b4 : 0 ≤ (l + 1) ^ 2 - D' := by nlinarith
  have c := mul_le_mul (mul_le_mul a1 a3 b3 (b1.trans a1)) (mul_le_mul a2 a4 b4 (b2.trans a2)) (mul_nonneg b2 b4)
    (mul_nonneg (b1.trans a1) (b3.trans a3))
  have hden : 0 < 16 * (4 * l ^ 2 - 1) := by nlinarith
  unfold Fl
  rw [← mul_div_assoc]
  refine div_le_div₀ ?_ (c.trans (le_of_eq (by ring))) hden (by nlinarith)
  exact le_trans (mul_nonneg (mul_nonneg b1 b3) (mul_nonneg b2 b4)) (c.trans (le_of_eq (by ring)))

set_option maxHeartbeats 800000 in
include d0 d0' in
theorem Fl_dn {l : ℝ} (h1 : l0 + 1 ≤ l) (h2 : l + 2 ≤ L) : Fl s s' D D' l ≤ 4 * Fl s s' D D' (l + 1) := by
  have hl : 1 ≤ l := by linarith
  have t1 : (l + 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t2 : (l + 2) ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have t3 : l0 ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  have a1 : s ^ 2 - l ^ 2 ≤ 2 * (s ^ 2 - (l + 1) ^ 2) := by linarith
  have a2 : s' ^ 2 - l ^ 2 ≤ 2 * (s' ^ 2 - (l + 1) ^ 2) := by linarith
  have b1 : 0 ≤ s ^ 2 - l ^ 2 := by linarith
  have b2 : 0 ≤ s' ^ 2 - l ^ 2 := by linarith
  have b3 : 0 ≤ l ^ 2 - D := by linarith
  have b4 : 0 ≤ l ^ 2 - D' := by linarith
  have a3 : (l ^ 2 - D) * (l + 1) ^ 2 ≤ ((l + 1) ^ 2 - D) * l ^ 2 := by linarith [mul_nonneg d0 (by linarith : 0 ≤ 2 * l + 1)]
  have a4 : (l ^ 2 - D') * (l + 1) ^ 2 ≤ ((l + 1) ^ 2 - D') * l ^ 2 := by linarith [mul_nonneg d0' (by linarith : 0 ≤ 2 * l + 1)]
  have c1 := mul_le_mul a1 a2 b2 (b1.trans a1)
  have c2 := mul_le_mul a3 a4 (mul_nonneg b4 (sq_nonneg _)) (le_trans (mul_nonneg b3 (sq_nonneg _)) a3)
  have hu : 1 ≤ l ^ 2 := by nlinarith
  have hw : 1 ≤ (l + 1) ^ 2 := by nlinarith
  have hden : 0 < 16 * (4 * l ^ 2 - 1) := by linarith
  have hden' : 0 < 16 * (4 * (l + 1) ^ 2 - 1) := by linarith
  -- the factors with `D`
  have c3 : (l ^ 2 - D) * (l ^ 2 - D') * (4 * (l + 1) ^ 2 - 1) ≤ ((l + 1) ^ 2 - D) * ((l + 1) ^ 2 - D') * (4 * l ^ 2 - 1) := by
    set u := l ^ 2 with hu'
    set w := (l + 1) ^ 2 with hw'
    have hwu : u ≤ w := by rw [hu', hw']; nlinarith
    have k : u ^ 2 * (4 * w - 1) ≤ w ^ 2 * (4 * u - 1) := by
      have : w ^ 2 * (4 * u - 1) - u ^ 2 * (4 * w - 1) = (w - u) * (2 * (u * (w - 1)) + 2 * (w * (u - 1)) + (w + u)) := by ring
      have h3 : 0 ≤ (w - u) * (2 * (u * (w - 1)) + 2 * (w * (u - 1)) + (w + u)) :=
        mul_nonneg (by linarith) (by nlinarith [mul_nonneg (by linarith : 0 ≤ u) (by linarith : 0 ≤ w - 1), mul_nonneg (by linarith : 0 ≤ w) (by linarith : 0 ≤ u - 1)])
      linarith
    have g0 : 0 ≤ (l ^ 2 - D) * (l ^ 2 - D') := mul_nonneg b3 b4
    rw [← hu'] at g0
    have g1 : 0 ≤ (w - D) * (w - D') := mul_nonneg (by linarith) (by linarith)
    have hww : 0 < w ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hww
    calc (u - D) * (u - D') * (4 * w - 1) * w ^ 2 = ((u - D) * w * ((u - D') * w)) * (4 * w - 1) := by ring
      _ ≤ ((w - D) * u * ((w - D') * u)) * (4 * w - 1) := mul_le_mul_of_nonneg_right c2 (by linarith)
      _ = (w - D) * (w - D') * (u ^ 2 * (4 * w - 1)) := by ring
      _ ≤ (w - D) * (w - D') * (w ^ 2 * (4 * u - 1)) := mul_le_mul_of_nonneg_left k g1
      _ = _ := by ring
  unfold Fl
  rw [← mul_div_assoc, div_le_div_iff₀ hden hden']
  have c4 := mul_le_mul c1 c3 (mul_nonneg (mul_nonneg b3 b4) (by linarith)) (le_trans (mul_nonneg b1 b2) c1)
  exact dn_comb c4

omit hs hs' hD hD' h0 in
theorem lc_aux1 {S l : ℝ} (hl : 2 ≤ l) (hS : l + 1 ≤ S) : 0 ≤ (S ^ 2 - (l + 1) ^ 2) * (S ^ 2 - (l - 1) ^ 2) ∧
    (S ^ 2 - (l + 1) ^ 2) * (S ^ 2 - (l - 1) ^ 2) ≤ (S ^ 2 - l ^ 2) ^ 2 := by
  have h3 : (l + 1) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hS 2
  have h5 : (l - 1) ^ 2 ≤ (l + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h4 : (S ^ 2 - l ^ 2) ^ 2 - (S ^ 2 - (l + 1) ^ 2) * (S ^ 2 - (l - 1) ^ 2) = 2 * (S ^ 2 - (l + 1) ^ 2) + 4 * l ^ 2 + 4 * l + 1 := by ring
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  rw [← sub_nonneg, h4]
  have : 0 ≤ S ^ 2 - (l + 1) ^ 2 := by linarith
  positivity

omit hs hs' hD hD' h0 in
theorem lc_aux2 {E l : ℝ} (hl : 2 ≤ l) (h3 : 0 ≤ E) (h4 : E ≤ (l - 2) ^ 2) : 0 ≤ ((l + 1) ^ 2 - E) * ((l - 1) ^ 2 - E) ∧
    l ^ 4 * (((l + 1) ^ 2 - E) * ((l - 1) ^ 2 - E)) ≤ (l ^ 2 - E) ^ 2 * (l ^ 2 - 1) ^ 2 := by
  have h5 : (l - 2) ^ 2 ≤ (l - 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h6 : (l - 1) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h7 : l ^ 2 ≤ (l + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h8 : (2 : ℝ) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by norm_num) hl 2
  refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
  have e : (l ^ 2 - E) ^ 2 * (l ^ 2 - 1) ^ 2 - l ^ 4 * (((l + 1) ^ 2 - E) * ((l - 1) ^ 2 - E))
      = E * ((2 * l ^ 2 - 1) * (l ^ 2 - E) + l ^ 2 * (4 * l ^ 2 - 1)) := by ring
  rw [← sub_nonneg, e]
  exact mul_nonneg h3 (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) (by linarith)))

omit hs hs' hD hD' h0 in
theorem lc_key {l : ℝ} (hu : 4 ≤ l ^ 2) : (l ^ 2 - 1) ^ 4 * (4 * l ^ 2 - 1) ≤ l ^ 8 * (4 * l ^ 2 - 9) := by
  obtain ⟨x, hx⟩ : ∃ x, l ^ 2 = 4 + x := ⟨l ^ 2 - 4, by ring⟩
  have hx0 : 0 ≤ x := by linarith
  have e8 : l ^ 8 = (4 + x) ^ 4 := by rw [← hx]; ring
  rw [e8, hx, ← sub_nonneg]
  have : (4 + x) ^ 4 * (4 * (4 + x) - 9) - (4 + x - 1) ^ 4 * (4 * (4 + x) - 1) = 8 * x ^ 4 + 100 * x ^ 3 + 454 * x ^ 2 + 872 * x + 577 := by ring
  rw [this]; positivity

set_option maxHeartbeats 800000 in
include d0 d0' in
theorem Fl_lc {l : ℝ} (h1 : l0 + 2 ≤ l) (h2 : l + 1 < L) : Fl s s' D D' (l + 1) * Fl s s' D D' (l - 1) ≤ Fl s s' D D' l ^ 2 := by
  have hl : 2 ≤ l := by linarith
  have hx : l0 ^ 2 ≤ (l - 2) ^ 2 := pow_le_pow_left₀ h0 (by linarith) 2
  obtain ⟨p1, q1⟩ := lc_aux1 hl (show l + 1 ≤ s by linarith)
  obtain ⟨p2, q2⟩ := lc_aux1 hl (show l + 1 ≤ s' by linarith)
  obtain ⟨p3, q3⟩ := lc_aux2 hl d0 (hD.trans hx)
  obtain ⟨p4, q4⟩ := lc_aux2 hl d0' (hD'.trans hx)
  have hu : 4 ≤ l ^ 2 := by nlinarith
  have key := lc_key hu
  have hd1 : 0 < 4 * l ^ 2 - 1 := by linarith
  have hd9 : 0 < 4 * l ^ 2 - 9 := by linarith
  have cs := mul_le_mul q1 q2 p2 (sq_nonneg _)
  have cd := mul_le_mul q3 q4 (mul_nonneg (by positivity) p4) (by positivity)
  set X := (s ^ 2 - (l + 1) ^ 2) * (s ^ 2 - (l - 1) ^ 2) * ((s' ^ 2 - (l + 1) ^ 2) * (s' ^ 2 - (l - 1) ^ 2)) with hX
  set Y := ((l + 1) ^ 2 - D) * ((l - 1) ^ 2 - D) * (((l + 1) ^ 2 - D') * ((l - 1) ^ 2 - D')) with hY
  have hX0 : 0 ≤ X := mul_nonneg p1 p2
  have hY0 : 0 ≤ Y := mul_nonneg p3 p4
  have hl8 : 0 < l ^ 8 := by positivity
  have hG : 0 ≤ ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 := sq_nonneg _
  have cY : Y * (4 * l ^ 2 - 1) ≤ ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 * (4 * l ^ 2 - 9) := by
    refine le_of_mul_le_mul_right ?_ hl8
    calc Y * (4 * l ^ 2 - 1) * l ^ 8 = l ^ 4 * (((l + 1) ^ 2 - D) * ((l - 1) ^ 2 - D)) * (l ^ 4 * (((l + 1) ^ 2 - D') * ((l - 1) ^ 2 - D'))) * (4 * l ^ 2 - 1) := by
          rw [hY]; ring
      _ ≤ (l ^ 2 - D) ^ 2 * (l ^ 2 - 1) ^ 2 * ((l ^ 2 - D') ^ 2 * (l ^ 2 - 1) ^ 2) * (4 * l ^ 2 - 1) := mul_le_mul_of_nonneg_right cd hd1.le
      _ = ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 * ((l ^ 2 - 1) ^ 4 * (4 * l ^ 2 - 1)) := by ring
      _ ≤ ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 * (l ^ 8 * (4 * l ^ 2 - 9)) := mul_le_mul_of_nonneg_left key hG
      _ = _ := by ring
  have fin := mul_le_mul cs cY (mul_nonneg hY0 hd1.le) (by positivity)
  have e1 : Fl s s' D D' (l + 1) * Fl s s' D D' (l - 1) = X * Y / (256 * ((4 * l ^ 2 - 1) * (4 * l ^ 2 - 9))) := by
    unfold Fl
    rw [div_mul_div_comm, lc_swap]
    congr 1; ring
  have e2 : Fl s s' D D' l ^ 2 = ((s ^ 2 - l ^ 2) ^ 2 * (s' ^ 2 - l ^ 2) ^ 2) * ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 / (256 * (4 * l ^ 2 - 1) ^ 2) := by
    unfold Fl; rw [div_pow, lc_sq]; congr 1; ring
  rw [e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  generalize (s ^ 2 - l ^ 2) ^ 2 * (s' ^ 2 - l ^ 2) ^ 2 = Z at fin ⊢
  generalize ((l ^ 2 - D) * (l ^ 2 - D')) ^ 2 = G2 at fin ⊢
  generalize 4 * l ^ 2 - 1 = u1 at fin hd1 ⊢
  generalize 4 * l ^ 2 - 9 = u9 at fin ⊢
  have := mul_le_mul_of_nonneg_left fin (by positivity : 0 ≤ 256 * u1)
  linarith
end

set_option maxHeartbeats 1600000 in
/-- **smallest non-zero singular value of a path.** `n k` are the norms of the components of an eigenvector to the eigenvalue `lam`,
`be k ^ 2` the bonds; the bonds are at least `(L/8) k (K-k)`, log-concave, and neighbours differ by factors at most `4` and `2`. -/
theorem path_bound {K : ℕ} {lam L : ℝ} (hL : 0 < L) (hlam : lam ≠ 0) {n R be : ℕ → ℝ} (hn : ∀ k, 0 ≤ n k) (hnK : ∀ k, K ≤ k → n k = 0)
    (hRK : ∀ k, K ≤ k → R k = 0) (h0 : lam * n 0 ^ 2 = R 1) (h1 : ∀ k, lam * n (k + 1) ^ 2 = R (k + 2) + R (k + 1))
    (hne : ∃ k, n k ≠ 0) (hb0 : 1 < K → be 1 ^ 2 * n 1 ≤ |lam| * n 0)
    (hb : ∀ k, k + 2 < K → be (k + 2) ^ 2 * n (k + 2) ≤ |lam| * n (k + 1) + be (k + 1) ^ 2 * n k)
    (hpos : ∀ k, 1 ≤ k → k < K → 0 < be k) (hsz : ∀ k, 1 ≤ k → k < K → L / 8 * (k * ((K : ℝ) - k)) ≤ be k ^ 2)
    (hup : ∀ k, 1 ≤ k → k + 1 < K → be (k + 1) ≤ 2 * be k) (hdn : ∀ k, 1 ≤ k → k + 1 < K → be k ≤ √2 * be (k + 1))
    (hlc : ∀ k, 1 ≤ k → k + 2 < K → be (k + 2) * be k ≤ be (k + 1) ^ 2) : L / (16 * √2) ≤ |lam| := by
  set Λ := |lam| with hΛ
  have hΛ0 : 0 < Λ := abs_pos.2 hlam
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < √2 := by positivity
  have hs21 : 1 ≤ √2 := by nlinarith
  let th : ℕ → ℝ := fun i => if 2 * i + 1 < K then (be (2 * i + 1))⁻¹ else 0
  have th0 : ∀ i, 0 ≤ th i := fun i => by
    simp only [th]; split_ifs with h
    · exact (inv_pos.2 (hpos _ (by omega) h)).le
    · exact le_rfl
  let S : ℕ → ℝ := fun k => ∑ i ∈ range k, 2 * (n (2 * i) * th i)
  have S0 : ∀ k, 0 ≤ S k := fun k => sum_nonneg fun i _ => by have := mul_nonneg (hn (2 * i)) (th0 i); linarith
  have Ssucc : ∀ k, S (k + 1) = S k + 2 * (n (2 * k) * th k) := fun k => sum_range_succ _ _
  -- the triangular system solved from below
  have Z : ∀ k, 2 * k + 1 < K → be (2 * k + 1) ^ 2 * n (2 * k + 1) ≤ Λ * (n (2 * k) + be (2 * k) * S k) := by
    intro k
    induction k with
    | zero => intro h; simpa [S] using hb0 h
    | succ k ih =>
      intro h
      have h3 : 2 * k + 1 < K := by omega
      have b1 := hpos (2 * k + 1) (by omega) h3
      have b2 := hpos (2 * k + 2) (by omega) (by omega)
      have ih := ih h3
      have e := hb (2 * k + 1) (by omega)
      have ht : th k = (be (2 * k + 1))⁻¹ := if_pos h3
      have u1 := hup (2 * k + 1) (by omega) (by omega)
      -- `b' n ≤ Λ be' (S + 2 n/be)`
      have main : be (2 * k + 2) ^ 2 * n (2 * k + 1) ≤ Λ * (be (2 * k + 2) * S (k + 1)) := by
        rw [Ssucc, ht]
        have w1 : be (2 * k + 2) * (be (2 * k) * S k) ≤ be (2 * k + 1) ^ 2 * S k := by
          rcases k with _ | k
          · simp [S]
          · have := hlc (2 * (k + 1)) (by omega) (by omega)
            nlinarith [mul_le_mul_of_nonneg_right this (S0 (k + 1))]
        have w2 : be (2 * k + 2) * n (2 * k) ≤ be (2 * k + 1) ^ 2 * (2 * (n (2 * k) * (be (2 * k + 1))⁻¹)) := by
          have : be (2 * k + 1) ^ 2 * (2 * (n (2 * k) * (be (2 * k + 1))⁻¹)) = 2 * be (2 * k + 1) * n (2 * k) := by field_simp
          rw [this]; exact mul_le_mul_of_nonneg_right u1 (hn _)
        refine le_of_mul_le_mul_left ?_ (pow_pos b1 2)
        calc be (2 * k + 1) ^ 2 * (be (2 * k + 2) ^ 2 * n (2 * k + 1)) = be (2 * k + 2) ^ 2 * (be (2 * k + 1) ^ 2 * n (2 * k + 1)) := by ring
          _ ≤ be (2 * k + 2) ^ 2 * (Λ * (n (2 * k) + be (2 * k) * S k)) := mul_le_mul_of_nonneg_left ih (sq_nonneg _)
          _ = Λ * be (2 * k + 2) * (be (2 * k + 2) * n (2 * k) + be (2 * k + 2) * (be (2 * k) * S k)) := by ring
          _ ≤ Λ * be (2 * k + 2) * (be (2 * k + 1) ^ 2 * (2 * (n (2 * k) * (be (2 * k + 1))⁻¹)) + be (2 * k + 1) ^ 2 * S k) :=
            mul_le_mul_of_nonneg_left (add_le_add w2 w1) (mul_pos hΛ0 b2).le
          _ = _ := by ring
      calc be (2 * (k + 1) + 1) ^ 2 * n (2 * (k + 1) + 1) ≤ Λ * n (2 * k + 1 + 1) + be (2 * k + 1 + 1) ^ 2 * n (2 * k + 1) := e
        _ ≤ Λ * n (2 * k + 2) + Λ * (be (2 * k + 2) * S (k + 1)) := by linarith
        _ = _ := by ring_nf
  have Sm : ∀ k, k ≤ K → S k ≤ S K := fun k hk => by
    refine sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i _ _ => ?_
    have := mul_nonneg (hn (2 * i)) (th0 i); linarith
  have Z2 : ∀ k, k < K → n (2 * k + 1) ≤ √2 * Λ * S K * th k := by
    intro k hk
    by_cases h : 2 * k + 1 < K
    · have b1 := hpos (2 * k + 1) (by omega) h
      have ht : th k = (be (2 * k + 1))⁻¹ := if_pos h
      have hz := Z k h
      have w : n (2 * k) + be (2 * k) * S k ≤ √2 * be (2 * k + 1) * S (k + 1) := by
        rw [Ssucc, ht]
        have w1 : be (2 * k) * S k ≤ √2 * be (2 * k + 1) * S k := by
          rcases k with _ | k
          · simp [S]
          · exact mul_le_mul_of_nonneg_right (hdn (2 * (k + 1)) (by omega) h) (S0 _)
        have w2 : n (2 * k) ≤ √2 * be (2 * k + 1) * (2 * (n (2 * k) * (be (2 * k + 1))⁻¹)) := by
          have : √2 * be (2 * k + 1) * (2 * (n (2 * k) * (be (2 * k + 1))⁻¹)) = 2 * √2 * n (2 * k) := by field_simp
          rw [this]; nlinarith [hn (2 * k)]
        linarith
      rw [ht, ← div_eq_mul_inv, le_div_iff₀ b1]
      refine le_of_mul_le_mul_left ?_ b1
      calc be (2 * k + 1) * (n (2 * k + 1) * be (2 * k + 1)) = be (2 * k + 1) ^ 2 * n (2 * k + 1) := by ring
        _ ≤ Λ * (√2 * be (2 * k + 1) * S (k + 1)) := hz.trans (mul_le_mul_of_nonneg_left w hΛ0.le)
        _ ≤ Λ * (√2 * be (2 * k + 1) * S K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Sm _ hk) (by positivity)) hΛ0.le
        _ = _ := by ring
    · rw [hnK _ (by omega)]
      exact mul_nonneg (mul_nonneg (by positivity) (S0 _)) (th0 _)
  -- the two halves have the same norm
  set E := ∑ i ∈ range K, n (2 * i) ^ 2 with hE
  set O := ∑ i ∈ range K, n (2 * i + 1) ^ 2 with hO
  set Θ := ∑ i ∈ range K, th i ^ 2 with hTh
  have K0 : 0 < K := by
    obtain ⟨k, hk⟩ := hne
    by_contra h; exact hk (hnK k (by omega))
  have tele : ∀ m, lam * ∑ i ∈ range (m + 1), n (2 * i) ^ 2 - lam * ∑ i ∈ range (m + 1), n (2 * i + 1) ^ 2 = -R (2 * (m + 1)) := by
    intro m
    induction m with
    | zero =>
      have := h1 0
      simp only [zero_add, sum_range_one, mul_zero] at this ⊢
      linarith
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ _ (m + 1), mul_add lam, mul_add lam]
      have a := h1 (2 * m + 1)
      have b := h1 (2 * m + 2)
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at ih ⊢
      rw [show 2 * (m + 1 + 1) = 2 * m + 2 + 2 by ring]
      linarith
  have hEO : E = O := by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have := tele m
    rw [hRK _ (by omega), neg_zero, ← mul_sub] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hlam)
  have hEp : 0 < E := by
    obtain ⟨k, hk⟩ := hne
    have hkK : k < K := by by_contra h; exact hk (hnK k (by omega))
    have hk2 : 0 < n k ^ 2 := pow_pos (lt_of_le_of_ne (hn k) (Ne.symm hk)) 2
    rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_range.2 (by omega), hk2⟩
    · rw [hEO]; exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_range.2 (by omega), hk2⟩
  have hTh0 : 0 ≤ Θ := sum_nonneg fun _ _ => sq_nonneg _
  have hS2 : S K ^ 2 ≤ 4 * (E * Θ) := by
    have := sum_mul_sq_le_sq_mul_sq (range K) (fun i => n (2 * i)) th
    have e : S K = 2 * ∑ i ∈ range K, n (2 * i) * th i := by simp only [S, mul_sum]
    rw [e, mul_pow]; linarith
  have hO2 : O ≤ 2 * Λ ^ 2 * S K ^ 2 * Θ := by
    rw [hTh, mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc n (2 * i + 1) ^ 2 ≤ (√2 * Λ * S K * th i) ^ 2 := pow_le_pow_left₀ (hn _) (Z2 i (mem_range.1 hi)) 2
      _ = √2 ^ 2 * Λ ^ 2 * S K ^ 2 * th i ^ 2 := by ring
      _ = _ := by rw [hs2]
  have h8 : 1 ≤ 8 * Λ ^ 2 * Θ ^ 2 := by
    have : E ≤ 8 * Λ ^ 2 * Θ ^ 2 * E := by
      calc E = O := hEO
        _ ≤ 2 * Λ ^ 2 * S K ^ 2 * Θ := hO2
        _ ≤ 2 * Λ ^ 2 * (4 * (E * Θ)) * Θ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS2 (by positivity)) hTh0
        _ = _ := by ring
    by_contra h
    nlinarith
  -- the sum of the inverse bonds
  have hΘ : Θ ≤ 8 / L := by
    obtain ⟨m, hm⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0' | hm0
    · have : Θ = 0 := sum_eq_zero fun i hi => by
        simp only [th]; rw [if_neg (by omega)]; norm_num
      rw [this]; positivity
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have each : ∀ i ∈ range K, th i ^ 2 ≤ if i < m then 8 / (L * m) else 0 := by
      intro i hi
      have hi := mem_range.1 hi
      by_cases h : 2 * i + 1 < K
      · have ht : th i = (be (2 * i + 1))⁻¹ := if_pos h
        have hz := hsz (2 * i + 1) (by omega) h
        rw [ht, if_pos (by omega), inv_pow, ← one_div, div_le_div_iff₀ (pow_pos (hpos _ (by omega) h) 2) (by positivity)]
        have : (m : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) * ((K : ℝ) - ((2 * i + 1 : ℕ) : ℝ)) := by
          have h4 : (1 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * i + 1)
          have h5 : ((2 * i + 1 : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast h
          have h6 : (K : ℝ) = m + 1 := by exact_mod_cast hm
          nlinarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ L / 8)
        linarith
      · have : th i = 0 := if_neg h
        rw [this, zero_pow two_ne_zero]; split_ifs <;> first | positivity | exact le_rfl
    refine (sum_le_sum each).trans ?_
    rw [hm, sum_range_succ, if_neg (lt_irrefl m), add_zero, sum_congr rfl fun i hi => if_pos (mem_range.1 hi), sum_const, card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  have h9 : 1 ≤ 8 * Λ ^ 2 * (8 / L) ^ 2 :=
    h8.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTh0 hΘ 2) (by positivity))
  rw [div_le_iff₀ (by positivity)]
  have h10 : L ^ 2 ≤ (Λ * (16 * √2)) ^ 2 := by
    have : (Λ * (16 * √2)) ^ 2 = 512 * Λ ^ 2 := by rw [mul_pow, mul_pow, hs2]; ring
    rw [this]
    have h11 : 8 * Λ ^ 2 * (8 / L) ^ 2 = 512 * Λ ^ 2 / L ^ 2 := by field_simp; ring
    rw [h11, le_div_iff₀ (by positivity)] at h9
    linarith
  exact (abs_le_of_sq_le_sq' h10 (by positivity)).2

end QGVol
#print axioms QGVol.path_bound
#print axioms QGVol.Fl_lc
