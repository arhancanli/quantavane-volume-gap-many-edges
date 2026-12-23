import QGVolMNoGap

/-! # No smallest non-zero volume: class 6.4, and one vertex for every number of edges -/

namespace QGVol
open Complex Matrix Finset

/-- twice the spins: `1, u-1, 1, y, y-2` on the edges `0, …, 4`, `u-m` on edge `5` and `1` on the edges `6, 7, …` -/
def spN (m u y : ℕ) (K : ℕ) : ℕ :=
  if K = 0 then 1 else if K = 1 then u - 1 else if K = 2 then 1 else if K = 3 then y else if K = 4 then y - 2 else if K = 5 then u - m else 1

theorem spN_sum {m u : ℕ} (y : ℕ) (hm : 1 ≤ m) (hu : m < u) : ∑ i ∈ range m, spN m u y (5 + i) = u - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [sum_range_succ']
  have : ∀ i ∈ range k, spN (k + 1) u y (5 + (i + 1)) = 1 := fun i _ => by
    unfold spN; rw [if_neg, if_neg, if_neg, if_neg, if_neg, if_neg] <;> omega
  rw [sum_congr rfl this, sum_const, card_range]
  simp [spN]; omega

/-- infinitely many solutions of `4u² = 3y² + 1` -/
theorem pell_seq : ∀ n : ℕ, ∃ u y : ℕ, 4 * u ^ 2 = 3 * y ^ 2 + 1 ∧ n < u ∧ 3 ≤ u ∧ 3 ≤ y
  | 0 => ⟨13, 15, by norm_num, by norm_num, by norm_num, by norm_num⟩
  | n + 1 => by
    obtain ⟨u, y, h, h1, h2, h3⟩ := pell_seq n
    exact ⟨7 * u + 6 * y, 8 * u + 7 * y, by nlinarith, by omega, by omega, by omega⟩

/-- the eigenvalue `(√(4u²-13) - √(4u²-16))/2` of the text -/
noncomputable def lam (u : ℕ) : ℝ := (√(4 * (u : ℝ) ^ 2 - 13) - √(4 * (u : ℝ) ^ 2 - 16)) / 2

theorem lam_pos {u : ℕ} (hu : 3 ≤ u) : 0 < lam u := by
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 4 * (u : ℝ) ^ 2 - 16 by nlinarith) (show 4 * (u : ℝ) ^ 2 - 16 < 4 * (u : ℝ) ^ 2 - 13 by linarith)
  unfold lam; linarith

theorem lam_le {u : ℕ} (hu : 3 ≤ u) : lam u ≤ 3 / (2 * u) := by
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have a : (0 : ℝ) ≤ 4 * (u : ℝ) ^ 2 - 16 := by nlinarith
  have b : (0 : ℝ) ≤ 4 * (u : ℝ) ^ 2 - 13 := by linarith
  have ha := Real.sq_sqrt a
  have hb := Real.sq_sqrt b
  have h1 : (u : ℝ) ≤ √(4 * (u : ℝ) ^ 2 - 13) := Real.le_sqrt_of_sq_le (by nlinarith)
  have h2 := Real.sqrt_nonneg (4 * (u : ℝ) ^ 2 - 16)
  have h3 := lam_pos hu
  rw [le_div_iff₀ (by positivity)]
  have h4 : lam u * (√(4 * (u : ℝ) ^ 2 - 13) + √(4 * (u : ℝ) ^ 2 - 16)) = 3 / 2 := by unfold lam; linear_combination (hb - ha) / 2
  nlinarith

section fam
variable {m : ℕ} {tg : ℕ → Fin 3 → ℝ} {e' : ℕ → ℕ → ℝ} {s s' : ℝ}
  (h1 : ∀ i j k, i < j → j < k → k < m → eN tg (5 + i) (5 + j) (5 + k) = 1)
  (h2 : ∀ q i j, q < 5 → i < j → j < m → eN tg q (5 + i) (5 + j) = 1)
  (h3 : ∀ q r i, q < r → r < 5 → i < m → eN tg q r (5 + i) = e' q r) (hC : Cls (eN tg) e' s s')
include h1 h2 h3 hC

theorem Q_pell (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hm : 1 ≤ m) {u y : ℕ} (hp : 4 * u ^ 2 = 3 * y ^ 2 + 1) (hu : m < u) (hu3 : 3 ≤ u) (hy : 3 ≤ y) :
    ∃ v : Idx (fun K : Fin (5 + m) => spN m u y K) → ℂ, v ≠ 0 ∧ Inv (fun K : Fin (5 + m) => spN m u y K) v ∧
      Qop (fun K : Fin (5 + m) => tg K) (fun K => spN m u y K) *ᵥ v = ((lam u : ℝ) : ℂ) • v := by
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu3
  have hy' : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hp' : 4 * (u : ℝ) ^ 2 = 3 * (y : ℝ) ^ 2 + 1 := by exact_mod_cast hp
  have e1 : ((spN m u y 1 : ℕ) : ℝ) = u - 1 := by change ((u - 1 : ℕ) : ℝ) = _; rw [Nat.cast_sub (by omega)]; simp
  have e2 : ((u - 1 : ℕ) : ℝ) = u - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have e3 : ((spN m u y 3 : ℕ) : ℝ) = y := rfl
  have e4 : ((spN m u y 4 : ℕ) : ℝ) = y - 2 := by change ((y - 2 : ℕ) : ℝ) = _; rw [Nat.cast_sub (by omega)]; simp
  have a : (0 : ℝ) < 4 * (u : ℝ) ^ 2 - 16 := by nlinarith
  have b : (0 : ℝ) < 4 * (u : ℝ) ^ 2 - 13 := by linarith
  have ha := Real.sq_sqrt a.le
  have hb := Real.sq_sqrt b.le
  obtain ⟨v, hv0, hv, hQ⟩ := Q_eig h1 h2 h3 hC hs hs' (spN m u y) (D := u - 1) (r := u - 2) (r' := y - 2) rfl rfl (spN_sum y hm hu)
    (by change u - 1 + (u - 1) = _; omega) (by change _ ≤ u - 1; omega) (by omega) (by change y + (y - 2) = _; omega)
    (by change _ ≤ y; omega) (by change _ ≤ y - 2; omega) (α := √(4 * (u : ℝ) ^ 2 - 16) / 4) (α' := √(4 * (u : ℝ) ^ 2 - 13) / 4)
    (by rw [e1, e2]; linear_combination ha / 16) (div_ne_zero (Real.sqrt_pos.2 a).ne' (by norm_num))
    (by rw [e1, e2]; nlinarith) (by rw [e3, e4]; linear_combination hb / 16 + hp' / 16)
    (div_ne_zero (Real.sqrt_pos.2 b).ne' (by norm_num)) (by rw [e3, e4]; nlinarith)
  refine ⟨v, hv0, hv, hQ.trans ?_⟩
  congr 2
  unfold lam; ring

theorem fam_no_gap (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u y : ℕ, 4 * u ^ 2 = 3 * y ^ 2 + 1 ∧ m < u ∧ 3 ≤ y ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
      ∃ v : Idx (fun K : Fin (5 + m) => spN m u y K) → ℂ, v ≠ 0 ∧ Inv (fun K : Fin (5 + m) => spN m u y K) v ∧
        Vol (fun K : Fin (5 + m) => tg K) (fun K => spN m u y K) *ᵥ v = (x : ℂ) • v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / δ ^ 2)
  obtain ⟨u, y, hp, hu, hu3, hy⟩ := pell_seq (max n m)
  have hmu : m < u := lt_of_le_of_lt (le_max_right n m) hu
  obtain ⟨v, hv0, hv, hQ⟩ := Q_pell h1 h2 h3 hC hs hs' hm hp hmu hu3 hy
  have hl := lam_pos hu3
  have hV := Vol_eig _ _ hQ
  rw [abs_of_pos hl] at hV
  refine ⟨u, y, hp, hmu, hy, 2 * √(lam u), by positivity, ?_, v, hv0, hv, hV⟩
  have hu' : (n : ℝ) < u := by exact_mod_cast lt_of_le_of_lt (le_max_left n m) hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have h5 : 6 < u * δ ^ 2 := by
    have := hn.trans hu'
    rwa [div_lt_iff₀ (by positivity)] at this
  have h6 : lam u < (δ / 2) ^ 2 := by
    refine (lam_le hu3).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have := (Real.sqrt_lt' (by positivity : 0 < δ / 2)).2 h6
  linarith
end fam

/-- `τ(K,L,O,5)` at a six-valent vertex -/
noncomputable def tau6 (t : Fin 6 → Fin 3 → ℝ) (K L O : Fin 6) : ℝ := eps t K L O - eps t K L 5 + eps t K O 5 - eps t L O 5

/-- **Class 6.4.** If the only non-zero `τ` of a six-valent vertex are `±2` on the sets of four edges that contain `{0,1,5}` or `{2,3,4}`,
then for `4u² = 3y² + 1` and the spins `(1, u-1, 1, y, y-2, u-1)/2` the operator `Q` has on gauge invariant vectors the eigenvalue
`(√(4u²-13) - √(4u²-16))/2`. -/
theorem class64 (t : Fin 6 → Fin 3 → ℝ) {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (t012 : tau6 t 0 1 2 = 2 * s) (t013 : tau6 t 0 1 3 = 2 * s) (t014 : tau6 t 0 1 4 = 2 * s) (t234 : tau6 t 2 3 4 = 2 * s')
    (t023 : tau6 t 0 2 3 = 0) (t024 : tau6 t 0 2 4 = 0) (t034 : tau6 t 0 3 4 = 0) (t123 : tau6 t 1 2 3 = 0) (t124 : tau6 t 1 2 4 = 0)
    (t134 : tau6 t 1 3 4 = 0) {u y : ℕ} (hp : 4 * u ^ 2 = 3 * y ^ 2 + 1) (hu : 3 ≤ u) (hy : 3 ≤ y) :
    ∃ v : Idx ![1, u - 1, 1, y, y - 2, u - 1] → ℂ, v ≠ 0 ∧ Inv ![1, u - 1, 1, y, y - 2, u - 1] v ∧
      Qop t ![1, u - 1, 1, y, y - 2, u - 1] *ᵥ v = (((√(4 * (u : ℝ) ^ 2 - 13) - √(4 * (u : ℝ) ^ 2 - 16)) / 2 : ℝ) : ℂ) • v := by
  let tg : ℕ → Fin 3 → ℝ := fun K => if h : K < 6 then t ⟨K, h⟩ else 0
  have e1 : (fun K : Fin (5 + 1) => tg K) = t := by funext K; exact dif_pos K.2
  have e2 : (fun K : Fin (5 + 1) => spN 1 u y K) = ![1, u - 1, 1, y, y - 2, u - 1] := by funext K; fin_cases K <;> rfl
  have sq : ∀ x : ℝ, x = 1 ∨ x = -1 → x ^ 2 = 1 := by rintro x (rfl | rfl) <;> norm_num
  have := Q_pell (m := 1) (tg := tg) (e' := fun q r => eN tg q r 5) (s := s) (s' := s') (fun i j k a b c => by omega) (fun q i j a b c => by omega)
    (fun q r i a b c => by obtain rfl : i = 0 := by omega
                           rfl)
    ⟨t012, t013, t014, t023, t024, t034, t123, t124, t134, t234⟩ (sq s hs) (sq s' hs') le_rfl hp (by omega) hu hy
  rw [e1, e2] at this
  exact this

/-- the tangents `(1,-1,1), (1,0,1), (1,1,2), (1,2,2), (1,1,3)`, then `(1, -1/(i+4), 1/(i+4)²)` for `i = 0, 1, …` -/
noncomputable def tgs : ℕ → Fin 3 → ℝ
  | 0 => ![1, -1, 1]
  | 1 => ![1, 0, 1]
  | 2 => ![1, 1, 2]
  | 3 => ![1, 2, 2]
  | 4 => ![1, 1, 3]
  | i + 5 => ![1, -1 / (i + 4), 1 / (i + 4) ^ 2]

theorem tgs_arc (i : ℕ) : ∃ x : ℝ, -(1 / 4) ≤ x ∧ x < 0 ∧ x = -1 / (i + 4) ∧ tgs (5 + i) = ![1, x, x ^ 2] := by
  have h : (0 : ℝ) < i + 4 := by positivity
  refine ⟨-1 / (i + 4), ?_, div_neg_of_neg_of_pos (by norm_num) h, rfl, ?_⟩
  · rw [le_div_iff₀ h]; have : (0 : ℝ) ≤ i := by positivity
    linarith
  · rw [Nat.add_comm]
    change ![1, -1 / ((i : ℝ) + 4), 1 / ((i : ℝ) + 4) ^ 2] = _
    congr 3; rw [div_pow]; norm_num

theorem arc_lt {i j : ℕ} (h : i < j) : (-1 : ℝ) / (i + 4) < -1 / (j + 4) := by
  have : (i : ℝ) < j := by exact_mod_cast h
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

theorem eN_pos {tg : ℕ → Fin 3 → ℝ} {K L O : ℕ} (h : 0 < Matrix.det (Matrix.of ![tg K, tg L, tg O])) : eN tg K L O = 1 := by
  simp [eN, sign_pos h]
theorem eN_neg {tg : ℕ → Fin 3 → ℝ} {K L O : ℕ} (h : Matrix.det (Matrix.of ![tg K, tg L, tg O]) < 0) : eN tg K L O = -1 := by
  simp [eN, sign_neg h]

theorem det1 (a b c d e f : ℝ) : Matrix.det (Matrix.of ![![1, a, b], ![1, c, d], ![1, e, f]]) = (c - a) * (f - b) - (d - b) * (e - a) := by
  simp [Matrix.det_fin_three]; ring

theorem tgs_1 {i j k : ℕ} (h : i < j) (h' : j < k) : eN tgs (5 + i) (5 + j) (5 + k) = 1 := by
  obtain ⟨a, -, -, ea, ha⟩ := tgs_arc i
  obtain ⟨b, -, -, eb, hb⟩ := tgs_arc j
  obtain ⟨c, -, -, ec, hc⟩ := tgs_arc k
  have h1 := arc_lt h
  have h2 := arc_lt h'
  rw [← ea, ← eb] at h1
  rw [← eb, ← ec] at h2
  refine eN_pos ?_
  rw [ha, hb, hc, det1, show (b - a) * (c ^ 2 - a ^ 2) - (b ^ 2 - a ^ 2) * (c - a) = (b - a) * (c - b) * (c - a) by ring]
  exact mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (by linarith)

theorem tgs_2 {q i j : ℕ} (hq : q < 5) (h : i < j) : eN tgs q (5 + i) (5 + j) = 1 := by
  obtain ⟨a, a1, a2, ea, ha⟩ := tgs_arc i
  obtain ⟨b, b1, b2, eb, hb⟩ := tgs_arc j
  have h1 := arc_lt h
  rw [← ea, ← eb] at h1
  have hab := mul_pos_of_neg_of_neg a2 b2
  refine eN_pos ?_
  rw [ha, hb]
  have key : ∀ x z : ℝ, 0 < z - x * (a + b) + a * b → 0 < Matrix.det (Matrix.of ![![1, x, z], ![1, a, a ^ 2], ![1, b, b ^ 2]]) := by
    intro x z hz
    rw [det1, show (a - x) * (b ^ 2 - z) - (a ^ 2 - z) * (b - x) = (b - a) * (z - x * (a + b) + a * b) by ring]
    exact mul_pos (sub_pos.2 h1) hz
  interval_cases q <;> exact key _ _ (by linarith)

/-- signs `ε(q, r, a)` for `q < r < 5` and `a` on the arc -/
def e5 (q r : ℕ) : ℝ := if q = 2 ∧ r = 4 ∨ q = 3 ∧ r = 4 then 1 else -1

theorem tgs_3 {q r i : ℕ} (hq : q < r) (hr : r < 5) : eN tgs q r (5 + i) = e5 q r := by
  obtain ⟨a, a1, a2, ea, ha⟩ := tgs_arc i
  have h2 : 0 < a ^ 2 := by nlinarith [mul_pos_of_neg_of_neg a2 a2]
  have h3 : a ^ 2 ≤ 1 / 16 := by nlinarith
  interval_cases r <;> interval_cases q <;>
  first
  | (refine (eN_neg ?_).trans (by simp [e5]); rw [ha]; change Matrix.det (Matrix.of ![![1, _, _], ![1, _, _], ![1, _, _]]) < 0
     rw [det1]; linarith)
  | (refine (eN_pos ?_).trans (by simp [e5]); rw [ha]; change 0 < Matrix.det (Matrix.of ![![1, _, _], ![1, _, _], ![1, _, _]])
     rw [det1]; linarith)

theorem tgs_4 : eN tgs 0 1 2 = 1 ∧ eN tgs 0 1 3 = 1 ∧ eN tgs 0 1 4 = 1 ∧ eN tgs 0 2 3 = -1 ∧ eN tgs 0 2 4 = 1 ∧ eN tgs 0 3 4 = 1 ∧
    eN tgs 1 2 3 = -1 ∧ eN tgs 1 2 4 = 1 ∧ eN tgs 1 3 4 = 1 ∧ eN tgs 2 3 4 = 1 := by
  refine ⟨eN_pos ?_, eN_pos ?_, eN_pos ?_, eN_neg ?_, eN_pos ?_, eN_pos ?_, eN_neg ?_, eN_pos ?_, eN_pos ?_, eN_pos ?_⟩ <;>
    norm_num [tgs, Matrix.det_fin_three]

theorem tgs_cls : Cls (eN tgs) e5 1 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tgs_4
  constructor <;> simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> norm_num [e5]

theorem tgs_gp {K L O : ℕ} (h : K < L) (h' : L < O) : Matrix.det (Matrix.of ![tgs K, tgs L, tgs O]) ≠ 0 := by
  have key : eN tgs K L O ≠ 0 := by
    by_cases hO : O < 5
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tgs_4
      interval_cases O <;> interval_cases L <;> interval_cases K <;>
        simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> norm_num
    · obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hO)
      by_cases hL : L < 5
      · rw [tgs_3 h hL]; unfold e5; split_ifs <;> norm_num
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hL)
        by_cases hK : K < 5
        · rw [tgs_2 hK (by omega)]; norm_num
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hK)
          rw [tgs_1 (by omega) (by omega)]; norm_num
  intro h0
  exact key (by simp [eN, h0])

/-- **No smallest non-zero volume at `N ≥ 6` edges**: the vertex with the tangents `tgs` (all in general position), with the spins `spN`.
Every edge has spin at least `1/2`. -/
theorem no_gap_six_or_more (m : ℕ) (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u y : ℕ, 4 * u ^ 2 = 3 * y ^ 2 + 1 ∧ m < u ∧ 3 ≤ y ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
      ∃ v : Idx (fun K : Fin (5 + m) => spN m u y K) → ℂ, v ≠ 0 ∧ Inv (fun K : Fin (5 + m) => spN m u y K) v ∧
        Vol (fun K : Fin (5 + m) => tgs K) (fun K => spN m u y K) *ᵥ v = (x : ℂ) • v :=
  fam_no_gap (fun _ _ _ a b _ => tgs_1 a b) (fun _ _ _ a b _ => tgs_2 a b) (fun _ _ _ a b _ => tgs_3 a b) tgs_cls (by norm_num) (by norm_num) hm hδ

theorem tang_gp {K L O : Fin 5} (h : K < L) (h' : L < O) : Matrix.det (Matrix.of ![tang K, tang L, tang O]) ≠ 0 := by
  have p1 : ∀ x : ℝ, x = 1 → x ≠ 0 := by rintro x rfl; norm_num
  have p2 : ∀ x : ℝ, x = -1 → x ≠ 0 := by rintro x rfl; norm_num
  have key : eps tang K L O ≠ 0 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := tang_eps
    fin_cases K <;> fin_cases L <;> first | (exact absurd h (by decide)) | skip
    all_goals fin_cases O <;> first
      | (exact absurd h' (by decide)) | exact p1 _ h1 | exact p2 _ h2 | exact p2 _ h3 | exact p1 _ h4 | exact p1 _ h5 | exact p1 _ h6
      | exact p2 _ h7 | exact p2 _ h8 | exact p2 _ h9 | exact p2 _ h10
  intro h0
  exact key (by simp [eps, h0])

/-- **For every number `N ≥ 5` of edges there is a vertex in general position without a smallest non-zero volume**: for every `δ > 0` there are
spins, all at least `1/2` (`d K` is twice the spin of edge `K`), for which the volume operator has on gauge invariant vectors an
eigenvalue `x` with `0 < x < δ`. -/
theorem no_gap_every_N (N : ℕ) (hN : 5 ≤ N) :
    ∃ t : Fin N → Fin 3 → ℝ, (∀ K L O : Fin N, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0) ∧
      ∀ δ : ℝ, 0 < δ → ∃ d : Fin N → ℕ, (∀ K, 1 ≤ d K) ∧ ∃ x : ℝ, 0 < x ∧ x < δ ∧
        ∃ v : Idx d → ℂ, v ≠ 0 ∧ Inv d v ∧ Vol t d *ᵥ v = (x : ℂ) • v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨tang, fun K L O h h' => tang_gp h h', fun δ hδ => ?_⟩
    obtain ⟨n, hn, x, hx, hx', v, hv⟩ := volume_no_gap hδ
    refine ⟨spins n, fun K => ?_, x, hx, hx', v, hv⟩
    fin_cases K <;> simp [spins] <;> omega
  · refine ⟨fun K => tgs K, fun K L O h h' => tgs_gp h h', fun δ hδ => ?_⟩
    obtain ⟨u, y, -, hu, hy, x, hx, hx', v, hv⟩ := no_gap_six_or_more m hm hδ
    refine ⟨fun K => spN m u y K, fun K => ?_, x, hx, hx', v, hv⟩
    simp only [spN]; split_ifs <;> omega

end QGVol
#print axioms QGVol.class64
#print axioms QGVol.no_gap_six_or_more
#print axioms QGVol.no_gap_every_N
