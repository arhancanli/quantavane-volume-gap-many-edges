import QGVolMGapN
import QGVolAll

/-! # The vertex with a gap has a non-zero eigenvalue, for every number of edges

Spins `1/2, 1/2, m/2` and `m` edges of spin `1/2` coupled to the spin `m/2`; the first two edges have total spin `0`. On that state
`J_0·(J_1×J_2) = -i J_0·J_2`, and `(J_0·J_2)² = J_2²/4 - (J_0·J_2)/2` is not zero. -/

namespace QGVol
open Complex Matrix Finset

section gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B C : Fin 3 → Matrix ι ι ℂ}

theorem triple_herm' (hA : ∀ a, (A a)ᴴ = A a) (hB : ∀ a, (B a)ᴴ = B a) (hC : ∀ a, (C a)ᴴ = C a) (hBA : ∀ i j, B i * A j = A j * B i)
    (hCA : ∀ i j, C i * A j = A j * C i) (hCB : ∀ i j, C i * B j = B j * C i) : (triple A B C)ᴴ = triple A B C := by
  have k : ∀ i j l, C i * B j * A l = A l * (B j * C i) := fun i j l => by
    rw [hCB, Matrix.mul_assoc, hCA, ← Matrix.mul_assoc, hBA, Matrix.mul_assoc]
  simp only [triple, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, hA, hB, hC, sub_mul, mul_sub, k]

/-- a Hermitian matrix with `A v ≠ 0` has an eigenvector to a non-zero eigenvalue among the spectral parts of `v` -/
theorem part_ne {T : Matrix ι ι ℂ} (hT : Tᴴ = T) {v : ι → ℂ} (h : T *ᵥ v ≠ 0) : ∃ x : ℝ, x ≠ 0 ∧ Pr T x *ᵥ v ≠ 0 := by
  obtain ⟨x, hx⟩ := Pr_exists hT h
  have e : Pr T x *ᵥ (T *ᵥ v) = (x : ℂ) • Pr T x *ᵥ v := by
    rw [mulVec_mulVec, (Pr_comm hT (Commute.refl T) x).eq, ← mulVec_mulVec, A_Pr hT]
  rw [e] at hx
  exact ⟨x, fun h0 => hx (by rw [h0, ofReal_zero, zero_smul]), fun h0 => hx (by rw [h0, smul_zero])⟩

/-- `A·(B×C) v = -i (A·C) v` if `(A + B) v = 0` -/
theorem triple_sing (hA : Su2 A) (hBA : ∀ i j, B i * A j = A j * B i) (hCA : ∀ i j, C i * A j = A j * C i) (hCB : ∀ i j, C i * B j = B j * C i)
    {v : ι → ℂ} (hv : ∀ a, (A a + B a) *ᵥ v = 0) : triple A B C *ᵥ v = (-I) • dot A C *ᵥ v := by
  have hb : ∀ a, B a *ᵥ v = -(A a *ᵥ v) := fun a => by
    have := hv a
    rw [add_mulVec, add_comm] at this
    exact eq_neg_of_add_eq_zero_left this
  have k01 : A 0 *ᵥ (A 1 *ᵥ v) = A 1 *ᵥ (A 0 *ᵥ v) + I • A 2 *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, sub_eq_iff_eq_add.1 hA.h01, add_mulVec, smul_mulVec, add_comm]
  have k12 : A 1 *ᵥ (A 2 *ᵥ v) = A 2 *ᵥ (A 1 *ᵥ v) + I • A 0 *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, sub_eq_iff_eq_add.1 hA.h12, add_mulVec, smul_mulVec, add_comm]
  have k20 : A 2 *ᵥ (A 0 *ᵥ v) = A 0 *ᵥ (A 2 *ᵥ v) + I • A 1 *ᵥ v := by
    rw [mulVec_mulVec, mulVec_mulVec, sub_eq_iff_eq_add.1 hA.h20, add_mulVec, smul_mulVec, add_comm]
  rw [triple_cyc (A := C) (B := A) (C := B) (fun i j => (hCA j i).symm) (fun i j => (hCB j i).symm), ← dot_comm hCA]
  simp only [triple, dot, add_mulVec, sub_mulVec, ← mulVec_mulVec, hb, mulVec_neg, mulVec_sub, k01, k12, k20, mulVec_add, mulVec_smul]
  module

/-- spin one half `A` and `B` with total spin zero on `v`: `A·(B×C) v ≠ 0` if `C` has a spin `> 0` -/
theorem triple_ne (hA : Half A) (hC : Su2 C) (hBA : ∀ i j, B i * A j = A j * B i) (hCA : ∀ i j, C i * A j = A j * C i)
    (hCB : ∀ i j, C i * B j = B j * C i) {c : ℂ} (hc : c ≠ 0) (cC : dot C C = c • (1 : Matrix ι ι ℂ)) {v : ι → ℂ} (hv0 : v ≠ 0)
    (hv : ∀ a, (A a + B a) *ᵥ v = 0) : triple A B C *ᵥ v ≠ 0 := by
  intro h
  rw [triple_sing hA.su2 hBA hCA hCB hv] at h
  have h1 : dot A C *ᵥ v = 0 := (smul_eq_zero.1 h).resolve_left (neg_ne_zero.2 I_ne_zero)
  have h2 := congrArg (· *ᵥ v) (sq_dot hA hC hCA)
  simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, h1, mulVec_zero, smul_zero, sub_zero, cC, one_mulVec, smul_smul] at h2
  exact smul_ne_zero (mul_ne_zero (by norm_num) hc) hv0 h2.symm

/-- three spins one half: `T² = 3/32 - (A·B + A·C + B·C)/8` -/
theorem triple_half (hA : Half A) (hB : Half B) (hC : Half C) (hBA : ∀ i j, B i * A j = A j * B i) (hCA : ∀ i j, C i * A j = A j * C i)
    (hCB : ∀ i j, C i * B j = B j * C i) : triple A B C * triple A B C
      = (3 / 32 : ℂ) • (1 : Matrix ι ι ℂ) - (1 / 8 : ℂ) • (dot A B + dot A C + dot B C) := by
  have key : ∀ i j k i' j' k', (A i * (B j * C k)) * (A i' * (B j' * C k')) = (A i * A i') * ((B j * B j') * (C k * C k')) := fun i j k i' j' k' => by
    rw [Commute.mul_mul_mul_comm (Commute.mul_left (hBA j i') (hCA k i')), Commute.mul_mul_mul_comm (hCB k j')]
  simp only [triple, dot, add_mul, mul_add, sub_mul, mul_sub, key, hA.sq, hA.h01, hA.h12, hA.h20, hA.h10, hA.h21, hA.h02,
    hB.sq, hB.h01, hB.h12, hB.h20, hB.h10, hB.h21, hB.h02, hC.sq, hC.h01, hC.h12, hC.h20, hC.h10, hC.h21, hC.h02,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add, smul_sub]
  msI

theorem kill_of {K : Fin 3 → Matrix ι ι ℂ} (hK : Su2 K) (hh : ∀ a, (K a)ᴴ = K a) {w : ι → ℂ} (hp : pl K *ᵥ w = 0) (hz : K 2 *ᵥ w = 0)
    (a : Fin 3) : K a *ᵥ w = 0 :=
  dot_zero hh (by rw [cas_eq hK, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hp, hz]; simp) a
end gen

section pair
variable {N : ℕ} {d : Fin N → ℕ} {b : Fin N → Fin 6}

/-- two blocks with the same largest spin `D/2`, coupled to total spin zero -/
theorem pair_kill {j l : Fin 6} (hjl : j ≠ l) {D : ℕ} (hj : DD b d j = D) (hl : DD b d l = D) {F c : (Fin 6 → ℕ) → ℂ}
    (hF1 : ∀ k, F k = c k * gg D D D (k j) (k l)) (c1 : ∀ k n, c (Function.update k j n) = c k) (c2 : ∀ k n, c (Function.update k l n) = c k)
    (a : Fin 3) : (Bl b d j a + Bl b d l a) *ᵥ hF b F = 0 := by
  have hs : Su2 (fun a => Bl b d j a + Bl b d l a) := (Bl_su2 b j).add (Bl_su2 b l) (fun i k => Bl_comm b hjl.symm i k)
  have hp : pl (fun a => Bl b d j a + Bl b d l a) *ᵥ hF b F = 0 := by
    have e : pl (fun a => Bl b d j a + Bl b d l a) = pl (Bl b d j) + pl (Bl b d l) := by unfold pl; module
    rw [e, add_mulVec, pl_Bl, pl_Bl, hj, hl]
    funext x
    simp only [hF, hF1, c1, c2, Pi.add_apply, Pi.zero_apply, Function.update_self, Function.update_of_ne hjl, Function.update_of_ne hjl.symm]
    linear_combination ((nr x : ℂ) * c (kk b x)) * gg_up (le_refl D) (le_refl D) (kk b x j) (kk b x l)
  have hz : (Bl b d j 2 + Bl b d l 2) *ᵥ hF b F = 0 := by
    rw [add_mulVec, hz_Bl, hz_Bl, hj, hl]
    funext x
    simp only [hF, hF1, gg, Pi.add_apply, Pi.zero_apply]
    by_cases h : kk b x j + kk b x l = D
    · have h' : (kk b x j : ℂ) + kk b x l = D := by exact_mod_cast h
      rw [if_pos h, ← h']; ring
    · rw [if_neg h]; ring
  exact kill_of hs (fun a => by rw [conjTranspose_add, Bl_herm, Bl_herm]) hp hz a
end pair

namespace Three
/-- blocks: the edges `0, 1, 2` alone, the edges `3, 4, …` together -/
def b3 (K : ℕ) : Fin 6 := if h : K < 3 then ⟨K, by omega⟩ else 3
def bc (m : ℕ) (K : Fin (3 + m)) : Fin 6 := b3 K

theorem sum_b3 {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    (∑ K : Fin (3 + m) with bc m K = 0, f K = f 0) ∧ (∑ K : Fin (3 + m) with bc m K = 1, f K = f 1)
    ∧ (∑ K : Fin (3 + m) with bc m K = 2, f K = f 2) ∧ (∑ K : Fin (3 + m) with bc m K = 3, f K = ∑ i ∈ range m, f (3 + i)) := by
  have g : ∀ j : Fin 6, ∑ K : Fin (3 + m) with bc m K = j, f K = ∑ K ∈ range 3, (if b3 K = j then f K else 0)
      + ∑ i ∈ range m, (if (3 : Fin 6) = j then f (3 + i) else 0) := fun j => by
    rw [sum_filter]
    refine (Fin.sum_univ_eq_sum_range (fun K => if b3 K = j then f K else 0) (3 + m)).trans ?_
    rw [sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show b3 (3 + i) = 3 from dif_neg (by omega)]
  have b0 : b3 0 = 0 := rfl
  have b1 : b3 1 = 1 := rfl
  have b2 : b3 2 = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g] <;>
    simp (decide := true) only [sum_range_succ, sum_range_zero, b0, b1, b2, if_true, if_false, add_zero, zero_add, sum_const_zero]

/-- twice the spins: `1, 1, m`, and `1` for the edges `3, …, 2 + m` -/
def sp (m K : ℕ) : ℕ := if K = 2 then m else 1

/-- amplitudes: blocks `0, 1` and blocks `2, 3` each with total spin zero -/
noncomputable def F1 (m : ℕ) (k : Fin 6 → ℕ) : ℂ := gg 1 1 1 (k 0) (k 1) * gg m m m (k 2) (k 3)

theorem vec_ex (m : ℕ) : ∃ v : Idx (fun K : Fin (3 + m) => sp m K) → ℂ, v ≠ 0
    ∧ (∀ a, (Jx (fun K : Fin (3 + m) => sp m K) 0 a + Jx (fun K : Fin (3 + m) => sp m K) 1 a) *ᵥ v = 0)
    ∧ Inv (fun K : Fin (3 + m) => sp m K) v := by
  obtain ⟨d, hd⟩ : ∃ d : Fin (3 + m) → ℕ, d = fun K : Fin (3 + m) => sp m K := ⟨_, rfl⟩
  rw [← hd]
  have hdK : ∀ K : Fin (3 + m), d K = sp m K := fun K => by rw [hd]
  obtain ⟨s0, s1, s2, s3⟩ := sum_b3 m (sp m)
  have D0 : DD (bc m) d 0 = 1 := (sum_congr rfl fun K _ => hdK K).trans s0
  have D1 : DD (bc m) d 1 = 1 := (sum_congr rfl fun K _ => hdK K).trans s1
  have D2 : DD (bc m) d 2 = m := (sum_congr rfl fun K _ => hdK K).trans s2
  have D3 : DD (bc m) d 3 = m := by
    refine ((sum_congr rfl fun K _ => hdK K).trans s3).trans ?_
    rw [sum_congr rfl fun i _ => show sp m (3 + i) = 1 from if_neg (by omega)]; simp
  have BJ : ∀ j a, Bl (bc m) d j a = ∑ K : Fin (3 + m) with bc m K = j, Jx d (K : ℕ) a := fun j a =>
    sum_congr rfl fun K _ => (congrFun (Jx_fin d K) a).symm
  have B0 : ∀ a, Bl (bc m) d 0 a = Jx d 0 a := fun a => (BJ 0 a).trans (sum_b3 m fun K => Jx d K a).1
  have B1 : ∀ a, Bl (bc m) d 1 a = Jx d 1 a := fun a => (BJ 1 a).trans (sum_b3 m fun K => Jx d K a).2.1
  have B2 : ∀ a, Bl (bc m) d 2 a = Jx d 2 a := fun a => (BJ 2 a).trans (sum_b3 m fun K => Jx d K a).2.2.1
  have B3 : ∀ a, Bl (bc m) d 3 a = Pm (Jx d) m a := fun a => (BJ 3 a).trans (sum_b3 m fun K => Jx d K a).2.2.2
  have k1 : ∀ a, (Jx d 0 a + Jx d 1 a) *ᵥ hF (bc m) (F1 m) = 0 := fun a => by
    rw [← B0, ← B1]
    exact pair_kill (by decide) D0 D1 (c := fun k => gg m m m (k 2) (k 3)) (fun k => mul_comm _ _)
      (fun k n => by simp [Function.update_apply]) (fun k n => by simp [Function.update_apply]) a
  have k2 : ∀ a, (Jx d 2 a + Pm (Jx d) m a) *ᵥ hF (bc m) (F1 m) = 0 := fun a => by
    rw [← B2, ← B3]
    exact pair_kill (by decide) D2 D3 (c := fun k => gg 1 1 1 (k 0) (k 1)) (fun k => rfl)
      (fun k n => by simp [Function.update_apply]) (fun k n => by simp [Function.update_apply]) a
  refine ⟨hF (bc m) (F1 m), ?_, k1, fun a => ?_⟩
  · intro h
    let x : Idx d := fun K => ⟨if (K : ℕ) = 0 ∨ (K : ℕ) = 2 then 0 else 1, by
      rw [hdK K]; unfold sp; split_ifs <;> omega⟩
    obtain ⟨x0, x1, x2, x3⟩ := sum_b3 m (fun K => if K = 0 ∨ K = 2 then 0 else 1)
    have y0 : kk (bc m) x 0 = 0 := x0
    have y1 : kk (bc m) x 1 = 1 := x1
    have y2 : kk (bc m) x 2 = 0 := x2
    have y3 : kk (bc m) x 3 = m := by
      refine Eq.trans x3 ?_
      rw [sum_congr rfl fun i _ => if_neg (by omega : ¬ (3 + i = 0 ∨ 3 + i = 2))]; simp
    have hn : nr x ≠ 0 := prod_ne_zero_iff.2 fun K _ =>
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (x K).2))).ne'
    have := congrFun h x
    simp [hF, F1, gg, y0, y1, y2, y3, hn, Nat.factorial_ne_zero] at this
  · have e : ∑ K : Fin (3 + m), Jop d K a = Jx d 0 a + Jx d 1 a + (Jx d 2 a + Pm (Jx d) m a) := by
      have e1 : ∑ K : Fin (3 + m), Jop d K a = ∑ K : Fin (3 + m), Jx d (K : ℕ) a := sum_congr rfl fun K _ => by rw [Jx_fin]
      rw [e1, Fin.sum_univ_eq_sum_range (fun K => Jx d K a) (3 + m), sum_range_add]
      simp only [sum_range_succ, sum_range_zero, zero_add, ← add_assoc]; rfl
    rw [e, add_mulVec, k1, k2, add_zero]
end Three

section eig
variable {N : ℕ} (d : Fin N → ℕ)

theorem tot_dot (a : Fin 3) {K L : Fin N} (h : K ≠ L) : Commute (∑ M, Jop d M a) (dot (Jop d K) (Jop d L)) := by
  have e : ∑ M, Jop d M a = (Jop d K a + Jop d L a) + ∑ M ∈ (univ.erase K).erase L, Jop d M a := by
    rw [add_assoc, add_sum_erase _ (fun M => Jop d M a) (mem_erase.2 ⟨h.symm, mem_univ _⟩), add_sum_erase _ (fun M => Jop d M a) (mem_univ _)]
  rw [e]
  refine (rot_dot (Jop_su2 d K) (Jop_su2 d L) (Jop_comm d h.symm) a).add_left (Commute.sum_left _ _ _ fun M hM => ?_)
  obtain ⟨h1, h2⟩ := mem_erase.1 hM
  exact commute_dot (fun j => Jop_comm d (mem_erase.1 h2).1 a j) (fun j => Jop_comm d h1 a j)

theorem tot_triple (a : Fin 3) {K L O : Fin N} (KL : K ≠ L) (KO : K ≠ O) (LO : L ≠ O) :
    Commute (∑ M, Jop d M a) (triple (Jop d K) (Jop d L) (Jop d O)) := by
  have h := comm_dot (Jop_su2 d K) (Jop_comm d KL.symm) (Jop_comm d KO.symm) (Jop_comm d LO.symm)
  have e : triple (Jop d K) (Jop d L) (Jop d O) = (-I) • (I • triple (Jop d K) (Jop d L) (Jop d O)) := by rw [smul_smul]; simp
  have h1 := tot_dot d a KL
  have h2 := tot_dot d a KO
  rw [e, ← h]
  exact ((h1.mul_right h2).sub_right (h2.mul_right h1)).smul_right _

/-- a gauge invariant vector on which `J_K·(J_L×J_O)` is not zero gives a gauge invariant eigenvector to a non-zero eigenvalue -/
theorem ex_eig {K L O : Fin N} (KL : K ≠ L) (KO : K ≠ O) (LO : L ≠ O) {v : Idx d → ℂ} (hv : Inv d v)
    (h : triple (Jop d K) (Jop d L) (Jop d O) *ᵥ v ≠ 0) :
    ∃ (w : Idx d → ℂ) (x : ℝ), w ≠ 0 ∧ Inv d w ∧ x ≠ 0 ∧ triple (Jop d K) (Jop d L) (Jop d O) *ᵥ w = (x : ℂ) • w := by
  have hT := triple_herm' (Jop_herm d K) (Jop_herm d L) (Jop_herm d O) (Jop_comm d KL.symm) (Jop_comm d KO.symm) (Jop_comm d LO.symm)
  obtain ⟨x, hx, hw⟩ := part_ne hT h
  exact ⟨_, x, hw, fun a => by
    rw [mulVec_mulVec, ← (Pr_comm hT (tot_triple d a KL KO LO).symm x).eq, ← mulVec_mulVec, hv a, mulVec_zero], hx, A_Pr hT x v⟩
/-- edges `K, L` with total spin zero, `K` of spin `1/2` and `O` of spin `≥ 1/2` -/
theorem ex_sing {K L O : Fin N} (KL : K ≠ L) (KO : K ≠ O) (LO : L ≠ O) (dK : d K = 1) (dO : 1 ≤ d O) {v : Idx d → ℂ} (hv0 : v ≠ 0)
    (h1 : ∀ a, (Jop d K a + Jop d L a) *ᵥ v = 0) (hv : Inv d v) :
    ∃ (w : Idx d → ℂ) (x : ℝ), w ≠ 0 ∧ Inv d w ∧ x ≠ 0 ∧ triple (Jop d K) (Jop d L) (Jop d O) *ᵥ w = (x : ℂ) • w := by
  refine ex_eig d KL KO LO hv ?_
  have hc : (((d O : ℂ) + 1) / 2) ^ 2 - 1 / 4 ≠ 0 := by
    have hm0 : (d O : ℂ) ≠ 0 := by exact_mod_cast (by omega : d O ≠ 0)
    have hm2 : (d O : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d O + 2 ≠ 0)
    rw [show (((d O : ℂ) + 1) / 2) ^ 2 - 1 / 4 = d O * (d O + 2) / 4 by ring]
    exact div_ne_zero (mul_ne_zero hm0 hm2) (by norm_num)
  exact triple_ne (Jop_half d dK) (Jop_su2 d O) (Jop_comm d KL.symm) (Jop_comm d KO.symm) (Jop_comm d LO.symm) hc (Jop_cas d O) hv0 h1
end eig

namespace Three
/-- `m ≥ 1` edges beside the first three: spins `≥ 1/2` and a gauge invariant eigenvector of `J_0·(J_1×J_2)` to a non-zero eigenvalue -/
theorem T_eig (m : ℕ) (hm : 1 ≤ m) : ∃ (w : Idx (fun K : Fin (3 + m) => sp m K) → ℂ) (x : ℝ), w ≠ 0 ∧ Inv _ w ∧ x ≠ 0
    ∧ triple (Jop (fun K : Fin (3 + m) => sp m K) ⟨0, by omega⟩) (Jop _ ⟨1, by omega⟩) (Jop _ ⟨2, by omega⟩) *ᵥ w = (x : ℂ) • w := by
  obtain ⟨v, hv0, h1, hv⟩ := vec_ex m
  have d0 : (fun K : Fin (3 + m) => sp m K) ⟨0, by omega⟩ = 1 := by simp [sp]
  have d2 : 1 ≤ (fun K : Fin (3 + m) => sp m K) ⟨2, by omega⟩ := by simpa [sp] using hm
  generalize (fun K : Fin (3 + m) => sp m K) = d at *
  have e0 : Jx d 0 = Jop d ⟨0, by omega⟩ := Jx_fin d ⟨0, by omega⟩
  have e1 : Jx d 1 = Jop d ⟨1, by omega⟩ := Jx_fin d ⟨1, by omega⟩
  rw [e0, e1] at h1
  exact ex_sing d (by simp) (by simp) (by simp) d0 d2 hv0 h1 hv
end Three

/-- **Corollary "every number of edges", first half, complete.** For every `N ≥ 4` there is an `N`-valent vertex in general position such that
over all spins every non-zero eigenvalue of `Q` on gauge invariant vectors has modulus at least `1/(8 √2)`, and such that for some spins, all
`≥ 1/2`, a non-zero eigenvalue occurs. -/
theorem gap_every_N_full (N : ℕ) (hN : 4 ≤ N) :
    ∃ t : Fin N → Fin 3 → ℝ, (∀ K L O : Fin N, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0) ∧
      (∀ (d : Fin N → ℕ) (v : Idx d → ℂ), v ≠ 0 → Inv d v → ∀ x : ℝ, x ≠ 0 → Qop t d *ᵥ v = (x : ℂ) • v → 1 / (8 * √2) ≤ |x|) ∧
      ∃ (d : Fin N → ℕ) (v : Idx d → ℂ) (x : ℝ), (∀ K, 1 ≤ d K) ∧ v ≠ 0 ∧ Inv d v ∧ x ≠ 0 ∧ Qop t d *ᵥ v = (x : ℂ) • v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N by omega)
  obtain ⟨w, x, hw0, hw, hx, h⟩ := Three.T_eig m (by omega)
  refine ⟨fun K => Three.tgs3 K, fun K L O h h' => Three.gp h h', fun d v hv0 hv x hx h => Three.arc_gap d hv0 hv hx h,
    fun K => Three.sp m K, w, -2 * x, fun K => ?_, hw0, hw, mul_ne_zero (by norm_num) hx, ?_⟩
  · change 1 ≤ Three.sp m K
    unfold Three.sp; split_ifs <;> omega
  · rw [Three.Q_arc _ hw, show Jx _ 0 = _ from Jx_fin _ (⟨0, by omega⟩ : Fin (3 + m)), show Jx _ 1 = _ from Jx_fin _ (⟨1, by omega⟩ : Fin (3 + m)),
      show Jx _ 2 = _ from Jx_fin _ (⟨2, by omega⟩ : Fin (3 + m)), h, smul_smul]
    push_cast; rfl

/-- four spins `1/2`: `J_0·(J_1×J_2)` has on gauge invariant vectors an eigenvalue of modulus `√3/4`, so `four_edges` is not empty -/
theorem four_half_value : ∃ (v : Idx (fun _ : Fin 4 => 1) → ℂ) (x : ℝ), v ≠ 0 ∧ Inv (fun _ : Fin 4 => 1) v ∧ |x| = √3 / 4 ∧
    triple (Jop (fun _ : Fin 4 => 1) 0) (Jop _ 1) (Jop _ 2) *ᵥ v = (x : ℂ) • v := by
  have key := Three.T_eig 1 le_rfl
  have hs : (fun K : Fin (3 + 1) => Three.sp 1 K) = fun _ => 1 := by funext K; simp [Three.sp]
  rw [hs] at key
  obtain ⟨w, x, hw0, hw, -, h⟩ := key
  change triple (Jop (fun _ : Fin 4 => 1) 0) (Jop _ 1) (Jop _ 2) *ᵥ w = (x : ℂ) • w at h
  refine ⟨w, x, hw0, hw, ?_, h⟩
  have hh : ∀ K : Fin 4, Half (Jop (fun _ : Fin 4 => 1) K) := fun K => Jop_half _ rfl
  have cc : ∀ {K L : Fin 4}, K ≠ L → ∀ i j, Jop (fun _ : Fin 4 => 1) K i * Jop _ L j = Jop _ L j * Jop _ K i := fun h => Jop_comm _ h
  have hT := congrArg (· *ᵥ w) (triple_half (hh 0) (hh 1) (hh 2) (cc (by decide)) (cc (by decide)) (cc (by decide)))
  generalize hJ : Jop (fun _ : Fin 4 => 1) = J at *
  have e : ∀ a, (J 0 a * J 1 a + J 0 a * J 2 a + J 1 a * J 2 a) *ᵥ w = (-1 / 4 : ℂ) • w := by
    intro a
    have hw := hw a
    rw [Fin.sum_univ_four, hJ, add_mulVec] at hw
    have h1 := eq_neg_of_add_eq_zero_left hw
    have c3 : J 3 a * (J 0 a + J 1 a + J 2 a) = (J 0 a + J 1 a + J 2 a) * J 3 a := by
      rw [mul_add, mul_add, cc (by decide) a a, cc (by decide : (3 : Fin 4) ≠ 1) a a, cc (by decide : (3 : Fin 4) ≠ 2) a a, add_mul, add_mul]
    have h2 : ((J 0 a + J 1 a + J 2 a) * (J 0 a + J 1 a + J 2 a)) *ᵥ w = (1 / 4 : ℂ) • w := by
      rw [← mulVec_mulVec, h1, mulVec_neg, mulVec_mulVec, ← c3, ← mulVec_mulVec, h1, mulVec_neg, neg_neg, mulVec_mulVec, (hh 3).sq, smul_mulVec,
        one_mulVec]
    have h3 : (J 0 a + J 1 a + J 2 a) * (J 0 a + J 1 a + J 2 a) = (3 / 4 : ℂ) • (1 : Matrix _ _ ℂ)
        + (2 : ℂ) • (J 0 a * J 1 a + J 0 a * J 2 a + J 1 a * J 2 a) := by
      simp only [mul_add, add_mul, (hh _).sq, cc (by decide : (1 : Fin 4) ≠ 0) a a, cc (by decide : (2 : Fin 4) ≠ 0) a a,
        cc (by decide : (2 : Fin 4) ≠ 1) a a]
      module
    rw [h3, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at h2
    linear_combination (norm := module) (1 / 2 : ℂ) • h2
  have es : dot (J 0) (J 1) + dot (J 0) (J 2) + dot (J 1) (J 2) = ∑ a, (J 0 a * J 1 a + J 0 a * J 2 a + J 1 a * J 2 a) := by
    rw [Fin.sum_univ_three]; unfold dot; abel
  simp only [← mulVec_mulVec, h, mulVec_smul] at hT
  rw [es, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, sumMV, sum_congr rfl fun a _ => e a, Fin.sum_univ_three] at hT
  have h4 : ((x : ℂ) * x - 3 / 16) • w = 0 := by linear_combination (norm := module) hT
  have h5 : x ^ 2 = 3 / 16 := by
    have := (smul_eq_zero.1 h4).resolve_right hw0
    have h6 : ((x ^ 2 : ℝ) : ℂ) = ((3 / 16 : ℝ) : ℂ) := by push_cast; linear_combination this
    exact_mod_cast h6
  refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 ?_
  rw [sq_abs, h5, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

end QGVol
#print axioms QGVol.gap_every_N_full
#print axioms QGVol.four_half_value
