import QGVolMSeven

/-! # Class 7.4 has no gap

Edges `0,1,2 | 3,4,5 | 6`; in the numbering of the list of classes these are the edges `0,2,4 | 1,3,6 | 5`. Twice the spins:
`1, u-1, u-1 | 1, y, y-2 | 2` with `4u² = 3y² + 1`. -/

namespace QGVol
open Complex Matrix Finset

section state
variable {N : ℕ} {d : Fin N → ℕ} {b : Fin N → Fin 6} {D : Fin 6 → ℕ} {r r' : ℕ}

/-- an edge of block `0` is in its highest state -/
theorem top_edge (K : Fin N) (hb : b K = 0) : pl (Jop d K) *ᵥ hF b (F0 D r r') = 0
    ∧ Jop d K 2 *ᵥ hF b (F0 D r r') = ((d K : ℂ) / 2) • hF b (F0 D r r') := by
  constructor
  · funext x
    rw [show pl (Jop d K) = act d K (up (d K)) from Jop_up K, up_hF, hb]
    simp [F0]
  · funext x
    have h : (Jop d K 2 *ᵥ hF b (F0 D r r')) x = ((d K : ℂ) / 2 - (x K : ℕ)) * hF b (F0 D r r') x := act_hz K _ x
    rw [h, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : kk b x 0 = 0
    · have h1 := le_kk b x K
      rw [hb, h0, Nat.le_zero] at h1
      rw [h1]; push_cast; ring
    · simp [hF, F0, h0]

theorem hw_z15 (h : DD b d 1 + DD b d 5 = 2 * r + 2) :
    (Bl b d 1 2 + Bl b d 5 2) *ᵥ hF b (F0 (DD b d) r r') = (1 : ℂ) • hF b (F0 (DD b d) r r') := by
  rw [add_mulVec, hz_Bl, hz_Bl]
  funext x
  simp only [hF, F0, gg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h' : (DD b d 1 : ℂ) + DD b d 5 = 2 * r + 2 := by exact_mod_cast h
  by_cases k1 : kk b x 1 + kk b x 5 = r
  · have k1' : (kk b x 1 : ℂ) + kk b x 5 = r := by exact_mod_cast k1
    rw [if_pos k1]
    generalize (kk b x 1 : ℂ) = s at *
    generalize (DD b d 1 : ℂ) = t at *
    obtain rfl : s = r - kk b x 5 := by linear_combination k1'
    obtain rfl : t = 2 * r + 2 - DD b d 5 := by linear_combination h'
    ring
  · rw [if_neg k1]; ring
end state

def b7 : Fin 7 → Fin 6 := ![0, 1, 5, 2, 3, 4, 0]

theorem sum_b7 {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ K with b7 K = 0, f K = f 0 + f 6) ∧ (∑ K with b7 K = 1, f K = f 1) ∧ (∑ K with b7 K = 5, f K = f 2)
    ∧ (∑ K with b7 K = 2, f K = f 3) ∧ (∑ K with b7 K = 3, f K = f 4) ∧ (∑ K with b7 K = 4, f K = f 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [sum_filter, Fin.sum_univ_seven] <;> simp [b7]

theorem state7 (d : Fin 7 → ℕ) {r r' : ℕ} (d0 : d 0 = 1) (d3 : d 3 = 1) (d6 : d 6 = 2) (h12 : d 1 + d 2 = 2 * r + 2) (r1 : r ≤ d 1) (r2 : r ≤ d 2)
    (h45 : d 4 + d 5 = 2 * r' + 2) (r4 : r' ≤ d 4) (r5 : r' ≤ d 5) {p q p' q' α α' : ℂ} (hp : ((d 1 : ℂ) + 1) / 2 = p) (hq : ((d 2 : ℂ) + 1) / 2 = q)
    (hp' : ((d 4 : ℂ) + 1) / 2 = p') (hq' : ((d 5 : ℂ) + 1) / 2 = q')
    (hα : α ^ 2 = ((p + q) ^ 2 - 2 ^ 2) * (2 ^ 2 - (p - q) ^ 2) / 16) (hα0 : α ≠ 0) (hg : 2 * p ^ 2 + 2 * q ^ 2 - 2 ^ 2 ≠ 0)
    (hα' : α' ^ 2 = ((p' + q') ^ 2 - 2 ^ 2) * (2 ^ 2 - (p' - q') ^ 2) / 16) (hα0' : α' ≠ 0) (hg' : 2 * p' ^ 2 + 2 * q' ^ 2 - 2 ^ 2 ≠ 0) :
    ∃ v : Idx d → ℂ, v ≠ 0 ∧ (∀ a, (∑ M ∈ range 7, Jx d M a) *ᵥ v = 0) ∧ triple (Jx d 0) (Jx d 1) (Jx d 2) *ᵥ v = α • v ∧
      triple (Jx d 3) (Jx d 4) (Jx d 5) *ᵥ v = α' • v := by
  have j0 : Jx d 0 = Jop d 0 := Jx_fin d 0
  have j1 : Jx d 1 = Jop d 1 := Jx_fin d 1
  have j2 : Jx d 2 = Jop d 2 := Jx_fin d 2
  have j3 : Jx d 3 = Jop d 3 := Jx_fin d 3
  have j4 : Jx d 4 = Jop d 4 := Jx_fin d 4
  have j5 : Jx d 5 = Jop d 5 := Jx_fin d 5
  have j6 : Jx d 6 = Jop d 6 := Jx_fin d 6
  have hB := fun a => sum_b7 (fun K => Jop d K a)
  have B0 : ∀ a, Bl b7 d 0 a = Jop d 0 a + Jop d 6 a := fun a => (hB a).1
  have B1 : ∀ a, Bl b7 d 1 a = Jop d 1 a := fun a => (hB a).2.1
  have B2 : ∀ a, Bl b7 d 5 a = Jop d 2 a := fun a => (hB a).2.2.1
  have B3 : ∀ a, Bl b7 d 2 a = Jop d 3 a := fun a => (hB a).2.2.2.1
  have B4 : ∀ a, Bl b7 d 3 a = Jop d 4 a := fun a => (hB a).2.2.2.2.1
  have B5 : ∀ a, Bl b7 d 4 a = Jop d 5 a := fun a => (hB a).2.2.2.2.2
  obtain ⟨-, D1, D2, D3, D4, D5⟩ := sum_b7 d
  change DD b7 d 1 = _ at D1
  change DD b7 d 5 = _ at D2
  change DD b7 d 2 = _ at D3
  change DD b7 d 3 = _ at D4
  change DD b7 d 4 = _ at D5
  obtain ⟨w, hwd⟩ : ∃ w : Idx d → ℂ, w = hF b7 (F0 (DD b7 d) r r') := ⟨_, rfl⟩
  have hw : w ≠ 0 := by
    let xn : Fin 7 → ℕ := ![0, r, 0, 0, r', 0, 0]
    have hx : ∀ K, xn K ≤ d K := fun K => by
      match K with
      | 0 => exact Nat.zero_le _
      | 1 => exact r1
      | 2 => exact Nat.zero_le _
      | 3 => exact Nat.zero_le _
      | 4 => exact r4
      | 5 => exact Nat.zero_le _
      | 6 => exact Nat.zero_le _
    let x : Idx d := fun K => ⟨xn K, Nat.lt_succ_iff.2 (hx K)⟩
    obtain ⟨X0, X1, X2, X3, X4, X5⟩ := sum_b7 xn
    rw [hwd]
    refine hw_ne x X0 X3 ?_ ?_
    · change kk b7 x 1 = r at X1; change kk b7 x 5 = 0 at X2; rw [X1, X2, Nat.add_zero]
    · change kk b7 x 3 = r' at X4; change kk b7 x 4 = 0 at X5; rw [X4, X5, Nat.add_zero]
  obtain ⟨p0, y0⟩ := top_edge (d := d) (D := DD b7 d) (r := r) (r' := r') 0 (show b7 0 = 0 from rfl)
  obtain ⟨p6, y6⟩ := top_edge (d := d) (D := DD b7 d) (r := r) (r' := r') 6 (show b7 6 = 0 from rfl)
  have q1 := hw_pl1 (b := b7) (d := d) (r := r) (r' := r') (by rw [D1]; exact r1) (by rw [D2]; exact r2)
  have q2 := hw_pl2 (b := b7) (d := d) (r := r) (r' := r') (by rw [D4]; exact r4) (by rw [D5]; exact r5)
  have q3 := hw_z15 (b := b7) (d := d) (r := r) (r' := r') (by rw [D1, D2]; exact h12)
  have q4 := hw_z2 (b := b7) (d := d) (r := r) (r' := r') (by rw [D3]; exact d3) (by rw [D4, D5]; exact h45)
  rw [← hwd] at p0 y0 p6 y6 q1 q2 q3 q4
  simp only [B0, B1, B2, B3, B4, B5] at q1 q2 q3 q4
  have cas : ∀ (K : Fin 7) {c : ℂ}, ((d K : ℂ) + 1) / 2 = c → dot (Jop d K) (Jop d K) *ᵥ w = (c ^ 2 - 1 / 4) • w := fun K c h => by
    rw [Jop_cas, h, smul_mulVec, one_mulVec]
  refine exists_eig7 (Jx_su2 d) (Jx_comm d) (fun K a => ?_) (by rw [j0]; exact Jop_half d d0) (by rw [j3]; exact Jop_half d d3) rfl rfl hw
    (by rw [j1]; exact cas 1 hp) (by rw [j2]; exact cas 2 hq) (by rw [j4]; exact cas 4 hp') (by rw [j5]; exact cas 5 hq') ?_ ?_ ?_ ?_
    (by rw [j6]; exact p6) (by rw [j6, y6, d6]; norm_num) hα hα0 hg hα' hα0' hg'
  · by_cases hK : K < 7
    · rw [show Jx d K = Jop d ⟨K, hK⟩ from Jx_fin d ⟨K, hK⟩]; exact Jop_herm d _ a
    · rw [Jx_out d hK]; simp
  · rw [j0, j1, j2]
    have e : pl (fun a => Jop d 0 a + (Jop d 1 a + Jop d 2 a)) = pl (fun a => Jop d 0 a + Jop d 6 a + (Jop d 1 a + Jop d 2 a)) - pl (Jop d 6) := by
      unfold pl; module
    rw [e, sub_mulVec, q1, p6, sub_zero]
  · change (Jx d 0 2 + (Jx d 1 2 + Jx d 2 2)) *ᵥ w = _
    rw [j0, j1, j2, add_mulVec, y0, q3, d0]; push_cast; module
  · rw [j3, j4, j5]; exact q2
  · change (Jx d 3 2 + (Jx d 4 2 + Jx d 5 2)) *ᵥ w = _
    rw [j3, j4, j5]; exact q4

/-- `τ(K,L,O,6)` at a seven-valent vertex -/
noncomputable def tau7 (t : Fin 7 → Fin 3 → ℝ) (K L O : Fin 7) : ℝ := eps t K L O - eps t K L 6 + eps t K O 6 - eps t L O 6

/-- the only non-zero `τ` are `2s` on the sets of four edges that contain `{0,1,2}` and `2s'` on those that contain `{3,4,5}` -/
def Cls74 (t : Fin 7 → Fin 3 → ℝ) (s s' : ℝ) : Prop := ∀ K L O : Fin 7, K < L → L < O → O < 6 →
  tau7 t K L O = if (K : ℕ) = 0 ∧ (L : ℕ) = 1 ∧ (O : ℕ) = 2 then 2 * s else if (K : ℕ) = 3 ∧ (L : ℕ) = 4 ∧ (O : ℕ) = 5 then 2 * s' else 0

/-- **Class 7.4**: for `4u² = 3y² + 1` and the spins `(1, u-1, u-1, 1, y, y-2, 2)/2` the operator `Q` has on gauge invariant vectors the
eigenvalue `(√(4u²-13) - √(4u²-16))/2`. -/
theorem class74 (t : Fin 7 → Fin 3 → ℝ) {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (ht : Cls74 t s s')
    {u y : ℕ} (hp : 4 * u ^ 2 = 3 * y ^ 2 + 1) (hu : 3 ≤ u) (hy : 3 ≤ y) :
    ∃ v : Idx ![1, u - 1, u - 1, 1, y, y - 2, 2] → ℂ, v ≠ 0 ∧ Inv ![1, u - 1, u - 1, 1, y, y - 2, 2] v ∧
      Qop t ![1, u - 1, u - 1, 1, y, y - 2, 2] *ᵥ v = (((√(4 * (u : ℝ) ^ 2 - 13) - √(4 * (u : ℝ) ^ 2 - 16)) / 2 : ℝ) : ℂ) • v := by
  have hu' : (3 : ℝ) ≤ u := by exact_mod_cast hu
  have hy' : (3 : ℝ) ≤ y := by exact_mod_cast hy
  have hpr : 4 * (u : ℝ) ^ 2 = 3 * (y : ℝ) ^ 2 + 1 := by exact_mod_cast hp
  have a : (0 : ℝ) < 4 * (u : ℝ) ^ 2 - 16 := by nlinarith
  have b : (0 : ℝ) < 4 * (u : ℝ) ^ 2 - 13 := by linarith
  have ha := Real.sq_sqrt a.le
  have hb := Real.sq_sqrt b.le
  have ha0 := (Real.sqrt_pos.2 a).ne'
  have hb0 := (Real.sqrt_pos.2 b).ne'
  generalize √(4 * (u : ℝ) ^ 2 - 16) = x at *
  generalize √(4 * (u : ℝ) ^ 2 - 13) = z at *
  have s1 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have s2 : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
  have s10 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have s20 : s' ≠ 0 := by rcases hs' with rfl | rfl <;> norm_num
  obtain ⟨d, hd⟩ : ∃ d : Fin 7 → ℕ, d = ![1, u - 1, u - 1, 1, y, y - 2, 2] := ⟨_, rfl⟩
  have e1 : d 1 = u - 1 := by rw [hd]; rfl
  have e2 : d 2 = u - 1 := by rw [hd]; rfl
  have e4 : d 4 = y := by rw [hd]; rfl
  have e5 : d 5 = y - 2 := by rw [hd]; rfl
  have r1 : (-(s * x) / 4) ^ 2 = (((u : ℝ) / 2 + (u : ℝ) / 2) ^ 2 - 2 ^ 2) * (2 ^ 2 - ((u : ℝ) / 2 - (u : ℝ) / 2) ^ 2) / 16 := by
    linear_combination x ^ 2 / 16 * s1 + ha / 16
  have r2 : (s' * z / 4) ^ 2 = ((((y : ℝ) + 1) / 2 + ((y : ℝ) - 1) / 2) ^ 2 - 2 ^ 2) * (2 ^ 2 - (((y : ℝ) + 1) / 2 - ((y : ℝ) - 1) / 2) ^ 2) / 16 := by
    linear_combination z ^ 2 / 16 * s2 + hb / 16 + hpr / 16
  have r3 : 2 * ((u : ℝ) / 2) ^ 2 + 2 * ((u : ℝ) / 2) ^ 2 - 2 ^ 2 ≠ 0 := by
    have : 0 < 2 * ((u : ℝ) / 2) ^ 2 + 2 * ((u : ℝ) / 2) ^ 2 - 2 ^ 2 := by nlinarith
    exact this.ne'
  have r4 : 2 * (((y : ℝ) + 1) / 2) ^ 2 + 2 * (((y : ℝ) - 1) / 2) ^ 2 - 2 ^ 2 ≠ 0 := by
    have : 0 < 2 * (((y : ℝ) + 1) / 2) ^ 2 + 2 * (((y : ℝ) - 1) / 2) ^ 2 - 2 ^ 2 := by nlinarith
    exact this.ne'
  obtain ⟨v, hv0, hv, hX, hX'⟩ := state7 d (r := u - 2) (r' := y - 2) (by rw [hd]; rfl) (by rw [hd]; rfl) (by rw [hd]; rfl)
    (by rw [e1, e2]; omega) (by rw [e1]; omega) (by rw [e2]; omega) (by rw [e4, e5]; omega) (by rw [e4]; omega) (by rw [e5])
    (p := ((((u : ℝ) / 2 : ℝ)) : ℂ)) (q := ((((u : ℝ) / 2 : ℝ)) : ℂ)) (p' := (((((y : ℝ) + 1) / 2 : ℝ)) : ℂ)) (q' := (((((y : ℝ) - 1) / 2 : ℝ)) : ℂ))
    (α := ((-(s * x) / 4 : ℝ) : ℂ)) (α' := ((s' * z / 4 : ℝ) : ℂ))
    (by rw [e1, Nat.cast_sub (by omega)]; push_cast; ring) (by rw [e2, Nat.cast_sub (by omega)]; push_cast; ring)
    (by rw [e4]; push_cast; ring) (by rw [e5, Nat.cast_sub (by omega)]; push_cast; ring)
    (by exact_mod_cast r1) (by exact_mod_cast div_ne_zero (neg_ne_zero.2 (mul_ne_zero s10 ha0)) (by norm_num)) (by exact_mod_cast r3)
    (by exact_mod_cast r2) (by exact_mod_cast div_ne_zero (mul_ne_zero s20 hb0) (by norm_num)) (by exact_mod_cast r4)
  rw [← hd]
  refine ⟨v, hv0, fun a => ?_, ?_⟩
  · have := hv a
    rw [← Fin.sum_univ_eq_sum_range (fun K => Jx d K a) 7] at this
    rw [← this]; congr 1
  let tg : ℕ → Fin 3 → ℝ := fun K => if h : K < 7 then t ⟨K, h⟩ else 0
  have f1 : (fun K : Fin 7 => tg K) = t := by funext K; exact dif_pos K.2
  have E : ∀ K L O (hK : K < 7) (hL : L < 7) (hO : O < 7), eN tg K L O = eps t ⟨K, hK⟩ ⟨L, hL⟩ ⟨O, hO⟩ := fun K L O hK hL hO => by
    simp only [eN, eps, tg, dif_pos hK, dif_pos hL, dif_pos hO]
  have R := reduce7 (Jx_su2 d) (Jx_comm d) hv (fun K L O => ((eN tg K L O : ℝ) : ℂ)) (s := (s : ℂ)) (s' := (s' : ℂ)) (fun K L O hKL hLO hO => by
    have h' : eN tg K L O - eN tg K L 6 + eN tg K O 6 - eN tg L O 6
        = if K = 0 ∧ L = 1 ∧ O = 2 then 2 * s else if K = 3 ∧ L = 4 ∧ O = 5 then 2 * s' else 0 := by
      rw [E K L O (by omega) (by omega) (by omega), E K L 6 (by omega) (by omega) (by omega), E K O 6 (by omega) (by omega) (by omega),
        E L O 6 (by omega) (by omega) (by omega)]
      exact ht ⟨K, by omega⟩ ⟨L, by omega⟩ ⟨O, by omega⟩ hKL hLO hO
    beta_reduce
    by_cases c1 : K = 0 ∧ L = 1 ∧ O = 2
    · rw [if_pos c1] at h' ⊢; exact_mod_cast h'
    · rw [if_neg c1] at h' ⊢
      by_cases c2 : K = 3 ∧ L = 4 ∧ O = 5
      · rw [if_pos c2] at h' ⊢; exact_mod_cast h'
      · rw [if_neg c2] at h' ⊢; exact_mod_cast h')
  have Q := Qop_range tg d
  rw [f1] at Q
  rw [Q, R, hX, hX', smul_smul, smul_smul, ← add_smul]
  congr 1
  have s1' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast s1
  have s2' : (s' : ℂ) ^ 2 = 1 := by exact_mod_cast s2
  push_cast
  linear_combination (-(x : ℂ) / 2) * s1' + (z : ℂ) / 2 * s2'

/-- **Class 7.4 has no gap**: for every `δ > 0` there are spins `≥ 1/2` and an eigenvalue `0 < x < δ` of the volume on gauge invariant vectors -/
theorem no_gap_class74 (t : Fin 7 → Fin 3 → ℝ) {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (ht : Cls74 t s s') {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : Fin 7 → ℕ) (v : Idx d → ℂ) (x : ℝ), (∀ K, 1 ≤ d K) ∧ v ≠ 0 ∧ Inv d v ∧ 0 < x ∧ x < δ ∧ Vol t d *ᵥ v = (x : ℂ) • v := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / δ ^ 2)
  obtain ⟨u, y, hp, hu, hu3, hy⟩ := pell_seq n
  obtain ⟨v, hv0, hv, hQ⟩ := class74 t hs hs' ht hp hu3 hy
  have hl := lam_pos hu3
  have hV := Vol_eig _ _ hQ
  change _ = ((2 * √|lam u| : ℝ) : ℂ) • v at hV
  rw [abs_of_pos hl] at hV
  refine ⟨_, v, 2 * √(lam u), fun K => ?_, hv0, hv, by positivity, ?_, hV⟩
  · match K with
    | 0 => exact le_rfl
    | 1 => change 1 ≤ u - 1; omega
    | 2 => change 1 ≤ u - 1; omega
    | 3 => exact le_rfl
    | 4 => change 1 ≤ y; omega
    | 5 => change 1 ≤ y - 2; omega
    | 6 => change 1 ≤ 2; omega
  have hu' : (n : ℝ) < u := by exact_mod_cast hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have h5 : 6 < u * δ ^ 2 := by
    have := hn.trans hu'
    rwa [div_lt_iff₀ (by positivity)] at this
  have h6 : lam u < (δ / 2) ^ 2 := by
    refine (lam_le hu3).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have := (Real.sqrt_lt' (by positivity : 0 < δ / 2)).2 h6
  linarith

/-- the tangents of class 7.4 in the list of classes, in the order `0,2,4,1,3,6,5` -/
def z74 : Fin 7 → Fin 3 → ℤ := ![![9, -9, -9], ![9, -8, -4], ![9, -8, 1], ![9, -2, 9], ![9, 4, 3], ![9, 9, 1], ![9, 3, -8]]
noncomputable def t74 (K : Fin 7) (i : Fin 3) : ℝ := (z74 K i : ℝ)
def dZ (K L O : Fin 7) : ℤ := z74 K 0 * z74 L 1 * z74 O 2 - z74 K 0 * z74 L 2 * z74 O 1 - z74 K 1 * z74 L 0 * z74 O 2
  + z74 K 1 * z74 L 2 * z74 O 0 + z74 K 2 * z74 L 0 * z74 O 1 - z74 K 2 * z74 L 1 * z74 O 0
def sZ (n : ℤ) : ℤ := if 0 < n then 1 else if n < 0 then -1 else 0

theorem det74 (K L O : Fin 7) : Matrix.det (Matrix.of ![t74 K, t74 L, t74 O]) = ((dZ K L O : ℤ) : ℝ) := by
  rw [Matrix.det_fin_three]
  change t74 K 0 * t74 L 1 * t74 O 2 - t74 K 0 * t74 L 2 * t74 O 1 - t74 K 1 * t74 L 0 * t74 O 2
    + t74 K 1 * t74 L 2 * t74 O 0 + t74 K 2 * t74 L 0 * t74 O 1 - t74 K 2 * t74 L 1 * t74 O 0 = _
  unfold dZ t74; push_cast; ring

theorem eps74 (K L O : Fin 7) : eps t74 K L O = ((sZ (dZ K L O) : ℤ) : ℝ) := by
  unfold eps
  rw [det74]
  unfold sZ
  rcases lt_trichotomy (dZ K L O) 0 with h | h | h
  · rw [sign_neg (by exact_mod_cast h), if_neg (by omega), if_pos h]; simp
  · rw [h]; simp
  · rw [sign_pos (by exact_mod_cast h), if_pos h]; simp

theorem t74_gp : ∀ K L O : Fin 7, K < L → L < O → Matrix.det (Matrix.of ![t74 K, t74 L, t74 O]) ≠ 0 := by
  have h : ∀ K L O : Fin 7, K < L → L < O → dZ K L O ≠ 0 := by decide +kernel
  intro K L O h1 h2
  rw [det74]; exact_mod_cast h K L O h1 h2

theorem t74_cls : Cls74 t74 1 1 := by
  have h : ∀ K L O : Fin 7, K < L → L < O → O < 6 → sZ (dZ K L O) - sZ (dZ K L 6) + sZ (dZ K O 6) - sZ (dZ L O 6)
      = if (K : ℕ) = 0 ∧ (L : ℕ) = 1 ∧ (O : ℕ) = 2 then 2 else if (K : ℕ) = 3 ∧ (L : ℕ) = 4 ∧ (O : ℕ) = 5 then 2 else 0 := by decide +kernel
  intro K L O h1 h2 h3
  have h' := congrArg (fun n : ℤ => (n : ℝ)) (h K L O h1 h2 h3)
  unfold tau7
  rw [eps74, eps74, eps74, eps74]
  simp only [Int.cast_sub, Int.cast_add] at h'
  rw [h']
  split_ifs <;> norm_num

end QGVol
#print axioms QGVol.class74
#print axioms QGVol.no_gap_class74
#print axioms QGVol.t74_gp
#print axioms QGVol.t74_cls
