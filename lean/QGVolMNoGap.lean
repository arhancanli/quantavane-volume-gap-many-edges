import QGVolMRed
import QGVolMVec
import QGVolVol

/-! # No smallest volume at six and more edges: the Pell sequence of spins

Twice the spins: `1, u-1, 1, y, y-2` on the edges `0, …, 4` and `u-1` in total on the edges `5, 6, …`, where `4u² = 3y² + 1`. -/

namespace QGVol
open Complex Matrix Finset

/-- the angular momentum of edge `K`, `0` if there is no such edge -/
noncomputable def Jx {N : ℕ} (d : Fin N → ℕ) (K : ℕ) (a : Fin 3) : Matrix (Idx d) (Idx d) ℂ := if h : K < N then Jop d ⟨K, h⟩ a else 0

theorem Jx_fin {N : ℕ} (d : Fin N → ℕ) (K : Fin N) : Jx d K = Jop d K := by funext a; simp [Jx]
theorem Jx_out {N : ℕ} (d : Fin N → ℕ) {K : ℕ} (h : ¬ K < N) : Jx d K = fun _ => 0 := by funext a; simp [Jx, h]

theorem Jx_su2 {N : ℕ} (d : Fin N → ℕ) (K : ℕ) : Su2 (Jx d K) := by
  by_cases h : K < N
  · rw [show Jx d K = Jop d ⟨K, h⟩ from Jx_fin d ⟨K, h⟩]; exact Jop_su2 d _
  · rw [Jx_out d h]; constructor <;> simp

theorem Jx_comm {N : ℕ} (d : Fin N → ℕ) (K L : ℕ) (hKL : K ≠ L) (i j : Fin 3) : Jx d K i * Jx d L j = Jx d L j * Jx d K i := by
  by_cases h : K < N
  · by_cases h' : L < N
    · rw [show Jx d K = Jop d ⟨K, h⟩ from Jx_fin d ⟨K, h⟩, show Jx d L = Jop d ⟨L, h'⟩ from Jx_fin d ⟨L, h'⟩]
      exact Jop_comm d (fun e => hKL (congrArg Fin.val e)) i j
    · rw [Jx_out d h']; simp
  · rw [Jx_out d h]; simp

/-- the block of edge `K`: the edges `5, 6, …` form one block -/
def bl5 (K : ℕ) : Fin 6 := if h : K < 5 then ⟨K, by omega⟩ else 5
def bb (m : ℕ) (K : Fin (5 + m)) : Fin 6 := bl5 K

theorem sum_block {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ K : Fin (5 + m) with bb m K = 0, f K = f 0) ∧ (∑ K : Fin (5 + m) with bb m K = 1, f K = f 1)
    ∧ (∑ K : Fin (5 + m) with bb m K = 2, f K = f 2) ∧ (∑ K : Fin (5 + m) with bb m K = 3, f K = f 3)
    ∧ (∑ K : Fin (5 + m) with bb m K = 4, f K = f 4) ∧ (∑ K : Fin (5 + m) with bb m K = 5, f K = ∑ i ∈ range m, f (5 + i)) := by
  have g : ∀ j : Fin 6, ∑ K : Fin (5 + m) with bb m K = j, f K = ∑ K ∈ range 5, (if bl5 K = j then f K else 0)
      + ∑ i ∈ range m, (if (5 : Fin 6) = j then f (5 + i) else 0) := fun j => by
    rw [sum_filter]
    refine (Fin.sum_univ_eq_sum_range (fun K => if bl5 K = j then f K else 0) (5 + m)).trans ?_
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show bl5 (5 + i) = 5 from dif_neg (by omega)]
  have b0 : bl5 0 = 0 := rfl
  have b1 : bl5 1 = 1 := rfl
  have b2 : bl5 2 = 2 := rfl
  have b3 : bl5 3 = 3 := rfl
  have b4 : bl5 4 = 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [g] <;>
    simp (decide := true) only [sum_range_succ, sum_range_zero, b0, b1, b2, b3, b4, if_true, if_false, add_zero, zero_add, sum_const_zero]

/-- `sgn det(t_K, t_L, t_O)` -/
noncomputable def eN (tg : ℕ → Fin 3 → ℝ) (K L O : ℕ) : ℝ := ((SignType.sign (Matrix.det (Matrix.of ![tg K, tg L, tg O])) : SignType) : ℝ)

/-- the signs of class 6.4: `τ(KLO5)` is `2s` for `KLO = 012, 013, 014`, `2s'` for `234` and `0` for the other six triples -/
structure Cls (e : ℕ → ℕ → ℕ → ℝ) (e' : ℕ → ℕ → ℝ) (s s' : ℝ) : Prop where
  t012 : e 0 1 2 - e' 0 1 + e' 0 2 - e' 1 2 = 2 * s
  t013 : e 0 1 3 - e' 0 1 + e' 0 3 - e' 1 3 = 2 * s
  t014 : e 0 1 4 - e' 0 1 + e' 0 4 - e' 1 4 = 2 * s
  t023 : e 0 2 3 - e' 0 2 + e' 0 3 - e' 2 3 = 0
  t024 : e 0 2 4 - e' 0 2 + e' 0 4 - e' 2 4 = 0
  t034 : e 0 3 4 - e' 0 3 + e' 0 4 - e' 3 4 = 0
  t123 : e 1 2 3 - e' 1 2 + e' 1 3 - e' 2 3 = 0
  t124 : e 1 2 4 - e' 1 2 + e' 1 4 - e' 2 4 = 0
  t134 : e 1 3 4 - e' 1 3 + e' 1 4 - e' 3 4 = 0
  t234 : e 2 3 4 - e' 2 3 + e' 2 4 - e' 3 4 = 2 * s'

theorem Qop_range {N : ℕ} (tg : ℕ → Fin 3 → ℝ) (d : Fin N → ℕ) : Qop (fun K : Fin N => tg K) d
    = S3 N (fun K L O => ((eN tg K L O : ℝ) : ℂ) • triple (Jx d K) (Jx d L) (Jx d O)) := by
  unfold Qop S3
  simp only [Finset.sum_range]
  refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => sum_congr rfl fun O _ => ?_
  by_cases h : K < L ∧ L < O
  · rw [if_pos h, if_pos (show (K : ℕ) < L ∧ (L : ℕ) < O from h), Jx_fin, Jx_fin, Jx_fin]; rfl
  · rw [if_neg h, if_neg (show ¬ ((K : ℕ) < L ∧ (L : ℕ) < O) from h)]

section eig
variable {m : ℕ} {tg : ℕ → Fin 3 → ℝ} {e' : ℕ → ℕ → ℝ} {s s' : ℝ}
  (h1 : ∀ i j k, i < j → j < k → k < m → eN tg (5 + i) (5 + j) (5 + k) = 1)
  (h2 : ∀ q i j, q < 5 → i < j → j < m → eN tg q (5 + i) (5 + j) = 1)
  (h3 : ∀ q r i, q < r → r < 5 → i < m → eN tg q r (5 + i) = e' q r) (hC : Cls (eN tg) e' s s')
include h1 h2 h3 hC

/-- on gauge invariant vectors `Q = -2 s J_0·(J_1×P) + 2 s' J_2·(J_3×J_4)`, `P` the total angular momentum of the edges `5, 6, …` -/
theorem Q_two (d : Fin (5 + m) → ℕ) {v : Idx d → ℂ} (hv : ∀ a, (∑ j, Bl (bb m) d j a) *ᵥ v = 0) :
    Qop (fun K : Fin (5 + m) => tg K) d *ᵥ v = (-(2 * (s : ℂ))) • triple (Bl (bb m) d 0) (Bl (bb m) d 1) (Bl (bb m) d 5) *ᵥ v
      + (2 * (s' : ℂ)) • triple (Bl (bb m) d 2) (Bl (bb m) d 3) (Bl (bb m) d 4) *ᵥ v := by
  have hB := fun a => sum_block m (fun K => Jx d K a)
  simp only [Jx_fin] at hB
  have a0 : Bl (bb m) d 0 = Jx d 0 := funext fun a => (hB a).1
  have a1 : Bl (bb m) d 1 = Jx d 1 := funext fun a => (hB a).2.1
  have a2 : Bl (bb m) d 2 = Jx d 2 := funext fun a => (hB a).2.2.1
  have a3 : Bl (bb m) d 3 = Jx d 3 := funext fun a => (hB a).2.2.2.1
  have a4 : Bl (bb m) d 4 = Jx d 4 := funext fun a => (hB a).2.2.2.2.1
  have a5 : Bl (bb m) d 5 = Pm (Jx d) m := funext fun a => (hB a).2.2.2.2.2
  have hz : ∀ a, ((∑ q ∈ range 5, Jx d q a) + Pm (Jx d) m a) *ᵥ v = 0 := fun a => by
    have := hv a
    rw [Fin.sum_univ_six, a0, a1, a2, a3, a4, a5] at this
    simpa only [sum_range_succ, sum_range_zero, zero_add] using this
  have hW : dot (Wm (Jx d) m) (fun a => (∑ q ∈ range 5, Jx d q a) + Pm (Jx d) m a) *ᵥ v = 0 := by
    simp only [dot, add_mulVec _ _ v, ← mulVec_mulVec]
    simp only [← add_mulVec, hz, mulVec_zero, add_zero]
  have k012 : ((eN tg 0 1 2 : ℝ) : ℂ) - ((e' 0 1 : ℝ) : ℂ) + ((e' 0 2 : ℝ) : ℂ) - ((e' 1 2 : ℝ) : ℂ) = 2 * (s : ℂ) := by
    exact_mod_cast hC.t012
  have k013 : ((eN tg 0 1 3 : ℝ) : ℂ) - ((e' 0 1 : ℝ) : ℂ) + ((e' 0 3 : ℝ) : ℂ) - ((e' 1 3 : ℝ) : ℂ) = 2 * (s : ℂ) := by
    exact_mod_cast hC.t013
  have k014 : ((eN tg 0 1 4 : ℝ) : ℂ) - ((e' 0 1 : ℝ) : ℂ) + ((e' 0 4 : ℝ) : ℂ) - ((e' 1 4 : ℝ) : ℂ) = 2 * (s : ℂ) := by
    exact_mod_cast hC.t014
  have k023 : ((eN tg 0 2 3 : ℝ) : ℂ) - ((e' 0 2 : ℝ) : ℂ) + ((e' 0 3 : ℝ) : ℂ) - ((e' 2 3 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t023
  have k024 : ((eN tg 0 2 4 : ℝ) : ℂ) - ((e' 0 2 : ℝ) : ℂ) + ((e' 0 4 : ℝ) : ℂ) - ((e' 2 4 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t024
  have k034 : ((eN tg 0 3 4 : ℝ) : ℂ) - ((e' 0 3 : ℝ) : ℂ) + ((e' 0 4 : ℝ) : ℂ) - ((e' 3 4 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t034
  have k123 : ((eN tg 1 2 3 : ℝ) : ℂ) - ((e' 1 2 : ℝ) : ℂ) + ((e' 1 3 : ℝ) : ℂ) - ((e' 2 3 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t123
  have k124 : ((eN tg 1 2 4 : ℝ) : ℂ) - ((e' 1 2 : ℝ) : ℂ) + ((e' 1 4 : ℝ) : ℂ) - ((e' 2 4 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t124
  have k134 : ((eN tg 1 3 4 : ℝ) : ℂ) - ((e' 1 3 : ℝ) : ℂ) + ((e' 1 4 : ℝ) : ℂ) - ((e' 3 4 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hC.t134
  have k234 : ((eN tg 2 3 4 : ℝ) : ℂ) - ((e' 2 3 : ℝ) : ℂ) + ((e' 2 4 : ℝ) : ℂ) - ((e' 3 4 : ℝ) : ℂ) = 2 * (s' : ℂ) := by
    exact_mod_cast hC.t234
  have R := reduce6 (Bl_su2 (d := d) (bb m)) (fun K L h => Bl_comm (bb m) h) hv
    (fun K L O => if (O : ℕ) = 5 then ((e' K L : ℝ) : ℂ) else ((eN tg K L O : ℝ) : ℂ)) (s := s) (s' := s')
    k012 k013 k014 k023 k024 k034 k123 k124 k134 k234
  rw [Qop_range, split3 (Jx_su2 d) (Jx_comm d) (e := fun K L O => ((eN tg K L O : ℝ) : ℂ)) (e' := fun q r => ((e' q r : ℝ) : ℂ)) (M := m)
    (fun i j k a b c => by exact_mod_cast h1 i j k a b c) (fun q i j a b c => by exact_mod_cast h2 q i j a b c)
    (fun q r i a b c => by exact_mod_cast h3 q r i a b c) m le_rfl, add_mulVec, hW, add_zero, five]
  rw [a0, a1, a2, a3, a4, a5] at R ⊢
  exact R

/-- the eigenvalue `2 (α' - α)`, `α` and `α'` the areas of the two triangles -/
theorem Q_eig (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) (dn : ℕ → ℕ) {D r r' : ℕ} (d0 : dn 0 = 1) (d2 : dn 2 = 1)
    (hD : ∑ i ∈ range m, dn (5 + i) = D) (hr : dn 1 + D = 2 * r + 2) (hr1 : r ≤ dn 1) (hrD : r ≤ D)
    (hr' : dn 3 + dn 4 = 2 * r' + 2) (hr3 : r' ≤ dn 3) (hr4 : r' ≤ dn 4) {α α' : ℝ}
    (hα : α ^ 2 = ((((dn 1 : ℝ) + 1) / 2 + ((D : ℝ) + 1) / 2) ^ 2 - 2 ^ 2) * (2 ^ 2 - (((dn 1 : ℝ) + 1) / 2 - ((D : ℝ) + 1) / 2) ^ 2) / 16)
    (hα0 : α ≠ 0) (hg : 2 * (((dn 1 : ℝ) + 1) / 2) ^ 2 + 2 * (((D : ℝ) + 1) / 2) ^ 2 - 2 ^ 2 ≠ 0)
    (hα' : α' ^ 2 = ((((dn 3 : ℝ) + 1) / 2 + ((dn 4 : ℝ) + 1) / 2) ^ 2 - 2 ^ 2)
      * (2 ^ 2 - (((dn 3 : ℝ) + 1) / 2 - ((dn 4 : ℝ) + 1) / 2) ^ 2) / 16)
    (hα0' : α' ≠ 0) (hg' : 2 * (((dn 3 : ℝ) + 1) / 2) ^ 2 + 2 * (((dn 4 : ℝ) + 1) / 2) ^ 2 - 2 ^ 2 ≠ 0) :
    ∃ v : Idx (fun K : Fin (5 + m) => dn K) → ℂ, v ≠ 0 ∧ Inv (fun K : Fin (5 + m) => dn K) v ∧
      Qop (fun K : Fin (5 + m) => tg K) (fun K => dn K) *ᵥ v = ((2 * (α' - α) : ℝ) : ℂ) • v := by
  set d : Fin (5 + m) → ℕ := fun K => dn K with hd
  obtain ⟨D0, D1, D2, D3, D4, D5⟩ := sum_block m dn
  change DD (bb m) d 0 = _ at D0
  change DD (bb m) d 1 = _ at D1
  change DD (bb m) d 2 = _ at D2
  change DD (bb m) d 3 = _ at D3
  change DD (bb m) d 4 = _ at D4
  change DD (bb m) d 5 = _ at D5
  rw [d0] at D0; rw [d2] at D2; rw [hD] at D5
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hs0' : s' ≠ 0 := fun h => by rw [h] at hs'; norm_num at hs'
  have half : ∀ j : Fin 6, DD (bb m) d j = 1 → (∃ K : Fin (5 + m), Bl (bb m) d j = Jop d K ∧ d K = 1) → Half (Bl (bb m) d j) := by
    rintro j _ ⟨K, h, h'⟩; rw [h]; exact Jop_half d h'
  have hB := fun a => sum_block m (fun K => Jx d K a)
  simp only [Jx_fin] at hB
  have H0 : Half (Bl (bb m) d 0) := half 0 D0 ⟨⟨0, by omega⟩, funext fun a => ((hB a).1).trans (congrFun (Jx_fin d ⟨0, by omega⟩) a), d0⟩
  have H2 : Half (Bl (bb m) d 2) := half 2 D2 ⟨⟨2, by omega⟩, funext fun a => ((hB a).2.2.1).trans (congrFun (Jx_fin d ⟨2, by omega⟩) a), d2⟩
  -- the starting vector is not zero
  let xn : ℕ → ℕ := fun K => if K = 1 then r else if K = 3 then r' else 0
  have hx : ∀ K, xn K ≤ dn K := fun K => by
    simp only [xn]; split_ifs with a b
    · rw [a]; exact hr1
    · rw [b]; exact hr3
    · exact Nat.zero_le _
  let x : Idx d := fun K => ⟨xn K, Nat.lt_succ_iff.2 (hx K)⟩
  obtain ⟨X0, X1, X2, X3, X4, X5⟩ := sum_block m xn
  have X5' : ∑ i ∈ range m, xn (5 + i) = 0 := sum_eq_zero fun i _ => by simp only [xn]; rw [if_neg (by omega), if_neg (by omega)]
  have hw : hF (d := d) (bb m) (F0 (DD (bb m) d) r r') ≠ 0 :=
    hw_ne x X0 X2 (by change kk (bb m) x 1 = r at X1; change kk (bb m) x 5 = _ at X5; rw [X1, X5, X5']; rfl)
      (by change kk (bb m) x 3 = r' at X3; change kk (bb m) x 4 = 0 at X4; rw [X3, X4]; rfl)
  have hα2 : (s * α) ^ 2 = ((((dn 1 : ℝ) + 1) / 2 + ((D : ℝ) + 1) / 2) ^ 2 - 2 ^ 2)
      * (2 ^ 2 - (((dn 1 : ℝ) + 1) / 2 - ((D : ℝ) + 1) / 2) ^ 2) / 16 := by rw [mul_pow, hs, one_mul, hα]
  have hα2' : (s' * α') ^ 2 = ((((dn 3 : ℝ) + 1) / 2 + ((dn 4 : ℝ) + 1) / 2) ^ 2 - 2 ^ 2)
      * (2 ^ 2 - (((dn 3 : ℝ) + 1) / 2 - ((dn 4 : ℝ) + 1) / 2) ^ 2) / 16 := by rw [mul_pow, hs', one_mul, hα']
  obtain ⟨v, hv0, hv, hX, hX'⟩ := exists_eig (Bl_su2 (d := d) (bb m)) (fun K L h => Bl_comm (bb m) h) (Bl_herm (bb m)) H0 H2 hw
    (Bl_cas _ _ 1) (Bl_cas _ _ 5) (Bl_cas _ _ 3) (Bl_cas _ _ 4) (hw_pl1 (by rw [D1]; exact hr1) (by rw [D5]; exact hrD))
    (hw_z1 D0 (by rw [D1, D5]; exact hr)) (hw_pl2 (by rw [D3]; exact hr3) (by rw [D4]; exact hr4)) (hw_z2 D2 (by rw [D3, D4]; exact hr'))
    (α := ((s * α : ℝ) : ℂ)) (α' := ((s' * α' : ℝ) : ℂ))
    (by rw [D1, D5]; have h := congrArg (fun x : ℝ => (x : ℂ)) hα2; push_cast at h ⊢; linear_combination h)
    (by exact_mod_cast mul_ne_zero hs0 hα0) (by rw [D1, D5]; exact fun h => hg (Complex.ofReal_eq_zero.1 (by push_cast; linear_combination h)))
    (by rw [D3, D4]; have h := congrArg (fun x : ℝ => (x : ℂ)) hα2'; push_cast at h ⊢; linear_combination h)
    (by exact_mod_cast mul_ne_zero hs0' hα0') (by rw [D3, D4]; exact fun h => hg' (Complex.ofReal_eq_zero.1 (by push_cast; linear_combination h)))
  refine ⟨v, hv0, fun a => ?_, ?_⟩
  · have := hv a
    have e : ∑ j, Bl (bb m) d j a = ∑ K, Jop d K a := by unfold Bl; exact sum_fiberwise _ _ _
    rwa [e] at this
  · rw [Q_two h1 h2 h3 hC d hv, hX, hX', smul_smul, smul_smul, ← add_smul]
    congr 1
    have e1 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    have e2 : (s' : ℂ) ^ 2 = 1 := by exact_mod_cast hs'
    push_cast
    linear_combination (-2 * (α : ℂ)) * e1 + 2 * (α' : ℂ) * e2
end eig

end QGVol
#print axioms QGVol.Q_eig
