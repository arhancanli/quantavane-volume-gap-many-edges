import QGVolMAlg
import QGVolMain
import Mathlib.Data.Nat.Choose.Basic

/-! # Blocks of edges on states that depend only on the total number of lowering steps in each block

`b : Fin N → Fin 6` sorts the edges into six blocks. On the vectors `hF b F`, `F` a function of the six numbers `kk b x j` of lowering
steps, the total angular momentum of block `j` acts like one spin `DD b d j / 2` (the edges of a block are coupled to the largest spin). -/

namespace QGVol
open Complex Matrix Finset

section one
theorem sumMV {κ ι : Type*} [Fintype ι] (s : Finset κ) (f : κ → Matrix ι ι ℂ) (v : ι → ℂ) :
    (∑ K ∈ s, f K) *ᵥ v = ∑ K ∈ s, f K *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_mulVec, ih]

theorem sq_up {d k : ℕ} (h : k ≤ d) : √(((k : ℝ) + 1) * (d - k)) * √(d.choose (k + 1) : ℝ) = (d - k) * √(d.choose k : ℝ) := by
  have h0 : (0 : ℝ) ≤ d - k := sub_nonneg.2 (by exact_mod_cast h)
  have h1 : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * (d - k) := by
    have := Nat.choose_succ_right_eq d k
    rw [← Nat.cast_sub h]; exact_mod_cast this
  rw [← Real.sqrt_mul (by positivity), show ((k : ℝ) + 1) * (d - k) * (d.choose (k + 1) : ℝ) = (d - k) ^ 2 * d.choose k by
    linear_combination ((d : ℝ) - k) * h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]

theorem sq_dn {d k : ℕ} (h : k ≤ d) : √((k : ℝ) * (d + 1 - k)) * √(d.choose (k - 1) : ℝ) = k * √(d.choose k : ℝ) := by
  rcases k with _ | k
  · simp
  have h0 : (0 : ℝ) ≤ d - k := sub_nonneg.2 (by exact_mod_cast (by omega : k ≤ d))
  have h1 : (d.choose (k + 1) : ℝ) * (k + 1) = d.choose k * (d - k) := by
    have := Nat.choose_succ_right_eq d k
    rw [← Nat.cast_sub (by omega : k ≤ d)]; exact_mod_cast this
  rw [Nat.add_sub_cancel]
  push_cast
  rw [show (d : ℝ) + 1 - (k + 1) = d - k by ring, ← Real.sqrt_mul (by positivity),
    show ((k : ℝ) + 1) * (d - k) * (d.choose k : ℝ) = (k + 1) ^ 2 * d.choose (k + 1) by
      linear_combination (-((k : ℝ) + 1)) * h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem dn_sum {d : ℕ} (i : Fin (d + 1)) (g : ℕ → ℂ) :
    ∑ k : Fin (d + 1), (up d)ᴴ i k * g k = ((√(((i : ℕ) : ℝ) * (d + 1 - (i : ℕ))) : ℝ) : ℂ) * g (i - 1) := by
  have e : ∀ k : Fin (d + 1), (up d)ᴴ i k = if (i : ℕ) = k + 1 then ((√(((k : ℕ) + 1) * (d - (k : ℕ))) : ℝ) : ℂ) else 0 := fun k => by
    rw [conjTranspose_apply, up]
    split_ifs
    · exact Complex.conj_ofReal _
    · simp
  by_cases hi : (i : ℕ) = 0
  · rw [hi]
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, ofReal_zero]
    exact sum_eq_zero fun k _ => by rw [e, if_neg (by omega), zero_mul]
  · have hi2 := i.2
    rw [sum_eq_single (⟨i - 1, by omega⟩ : Fin (d + 1))]
    · rw [e, if_pos (by simp only []; omega)]
      have : ((((i : ℕ) - 1 : ℕ) : ℕ) : ℝ) = (i : ℕ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [this]
      congr 3; ring_nf
    · intro k _ hk
      rw [e, if_neg (fun h => hk (Fin.ext (by simp only []; omega))), zero_mul]
    · simp

variable {N : ℕ} {d : Fin N → ℕ}
theorem act_dn (K : Fin N) (w : Idx d → ℂ) (x : Idx d) (g : ℕ → ℂ) (hg : ∀ k : Fin (d K + 1), w (Function.update x K k) = g k) :
    (act d K (up (d K))ᴴ *ᵥ w) x = ((√(((x K : ℕ) : ℝ) * (d K + 1 - (x K : ℕ))) : ℝ) : ℂ) * g (x K - 1) := by
  rw [act_mulVec]; simp only [hg]; exact dn_sum _ g

theorem Jop_dn (K : Fin N) : Jop d K 0 - I • Jop d K 1 = act d K (up (d K))ᴴ := by
  have : (up (d K))ᴴ = spinM (d K) 0 - I • spinM (d K) 1 := by
    change (up (d K))ᴴ = (1 / 2 : ℂ) • (up (d K) + (up (d K))ᴴ) - I • ((-I / 2) • (up (d K) - (up (d K))ᴴ))
    rw [smul_smul, show I * (-I / 2) = 1 / 2 by linear_combination (-1 / 2) * I_sq]; module
  have h := congrArg (actHom d K) this
  rw [map_sub, map_smul] at h
  exact h.symm
end one

section block
variable {N : ℕ} {d : Fin N → ℕ} (b : Fin N → Fin 6)

/-- number of lowering steps in block `j` -/
def kk (x : Idx d) (j : Fin 6) : ℕ := ∑ K with b K = j, (x K : ℕ)
/-- twice the largest spin of block `j` -/
def DD (d : Fin N → ℕ) (j : Fin 6) : ℕ := ∑ K with b K = j, d K
noncomputable def nr (x : Idx d) : ℝ := ∏ K, √((d K).choose (x K) : ℝ)
/-- the state with amplitude `Π √binom(d K, x K) · F(steps in the blocks)` -/
noncomputable def hF (F : (Fin 6 → ℕ) → ℂ) : Idx d → ℂ := fun x => (nr x : ℂ) * F (kk b x)
/-- total angular momentum of block `j` -/
noncomputable def Bl (d : Fin N → ℕ) (j : Fin 6) (a : Fin 3) : Matrix (Idx d) (Idx d) ℂ := ∑ K with b K = j, Jop d K a

theorem nr_update (x : Idx d) (K : Fin N) (k : Fin (d K + 1)) :
    nr (Function.update x K k) = √((d K).choose k : ℝ) * ∏ L ∈ univ.erase K, √((d L).choose (x L) : ℝ) := by
  unfold nr
  rw [← mul_prod_erase univ _ (mem_univ K), Function.update_self]
  congr 1
  exact prod_congr rfl fun L hL => by rw [Function.update_of_ne (ne_of_mem_erase hL)]

theorem nr_eq (x : Idx d) (K : Fin N) : nr x = √((d K).choose (x K) : ℝ) * ∏ L ∈ univ.erase K, √((d L).choose (x L) : ℝ) :=
  (mul_prod_erase univ (fun L => √((d L).choose (x L) : ℝ)) (mem_univ K)).symm

theorem le_kk (x : Idx d) (K : Fin N) : (x K : ℕ) ≤ kk b x (b K) :=
  single_le_sum (f := fun L => (x L : ℕ)) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ K, rfl⟩)

theorem kk_update (x : Idx d) (K : Fin N) (k : Fin (d K + 1)) :
    kk b (Function.update x K k) = Function.update (kk b x) (b K) (kk b x (b K) - x K + k) := by
  funext j
  by_cases h : j = b K
  · subst h
    rw [Function.update_self]
    have hm : K ∈ univ.filter (fun L => b L = b K) := mem_filter.2 ⟨mem_univ K, rfl⟩
    have e1 : kk b (Function.update x K k) (b K) = k + ∑ L ∈ (univ.filter (fun L => b L = b K)).erase K, (x L : ℕ) := by
      unfold kk
      rw [← add_sum_erase _ _ hm, Function.update_self]
      congr 1
      exact sum_congr rfl fun L hL => by rw [Function.update_of_ne (ne_of_mem_erase hL)]
    have e2 : kk b x (b K) = x K + ∑ L ∈ (univ.filter (fun L => b L = b K)).erase K, (x L : ℕ) :=
      (add_sum_erase _ (fun L => (x L : ℕ)) hm).symm
    rw [e1, e2]; omega
  · rw [Function.update_of_ne h]
    unfold kk
    refine sum_congr rfl fun L hL => ?_
    have : L ≠ K := fun h2 => h (by rw [← (mem_filter.1 hL).2, h2])
    rw [Function.update_of_ne this]

variable (F : (Fin 6 → ℕ) → ℂ)

theorem up_hF (K : Fin N) (x : Idx d) : (act d K (up (d K)) *ᵥ hF b F) x
    = ((d K : ℂ) - (x K : ℕ)) * ((nr x : ℂ) * F (Function.update (kk b x) (b K) (kk b x (b K) + 1))) := by
  rw [act_up K _ x (fun k => ((√((d K).choose k : ℝ) * ∏ L ∈ univ.erase K, √((d L).choose (x L) : ℝ) : ℝ) : ℂ)
    * F (Function.update (kk b x) (b K) (kk b x (b K) - x K + k))) (fun k => by rw [hF, nr_update, kk_update])]
  have h := sq_up (Nat.lt_succ_iff.1 (x K).2)
  have hl := le_kk b x K
  rw [show kk b x (b K) - (x K : ℕ) + ((x K : ℕ) + 1) = kk b x (b K) + 1 by omega, nr_eq x K, ← mul_assoc, ← ofReal_mul, ← mul_assoc, h]
  push_cast; ring

theorem dn_hF (K : Fin N) (x : Idx d) : (act d K (up (d K))ᴴ *ᵥ hF b F) x
    = ((x K : ℕ) : ℂ) * ((nr x : ℂ) * F (Function.update (kk b x) (b K) (kk b x (b K) - 1))) := by
  rw [act_dn K _ x (fun k => ((√((d K).choose k : ℝ) * ∏ L ∈ univ.erase K, √((d L).choose (x L) : ℝ) : ℝ) : ℂ)
    * F (Function.update (kk b x) (b K) (kk b x (b K) - x K + k))) (fun k => by rw [hF, nr_update, kk_update])]
  have h := sq_dn (Nat.lt_succ_iff.1 (x K).2)
  have hl := le_kk b x K
  rw [nr_eq x K, ← mul_assoc, ← ofReal_mul, ← mul_assoc, h]
  by_cases h0 : (x K : ℕ) = 0
  · simp [h0]
  · rw [show kk b x (b K) - (x K : ℕ) + ((x K : ℕ) - 1) = kk b x (b K) - 1 by omega]
    push_cast; ring

theorem pl_Bl (j : Fin 6) : pl (Bl b d j) *ᵥ hF b F
    = hF b (fun k => ((DD b d j : ℂ) - k j) * F (Function.update k j (k j + 1))) := by
  have e : pl (Bl b d j) = ∑ K with b K = j, act d K (up (d K)) := by
    unfold pl Bl
    rw [smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun K _ => Jop_up K
  funext x
  rw [e, sumMV, Finset.sum_apply]
  have : ∀ K ∈ univ.filter (fun K => b K = j), (act d K (up (d K)) *ᵥ hF b F) x
      = ((d K : ℂ) - (x K : ℕ)) * ((nr x : ℂ) * F (Function.update (kk b x) j (kk b x j + 1))) := fun K hK => by
    rw [up_hF, (mem_filter.1 hK).2]
  rw [sum_congr rfl this, ← sum_mul, sum_sub_distrib, hF]
  simp only [DD, kk, Nat.cast_sum]; ring

theorem mi_Bl (j : Fin 6) : mi (Bl b d j) *ᵥ hF b F = hF b (fun k => (k j : ℂ) * F (Function.update k j (k j - 1))) := by
  have e : mi (Bl b d j) = ∑ K with b K = j, act d K (up (d K))ᴴ := by
    unfold mi Bl
    rw [smul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun K _ => Jop_dn K
  funext x
  rw [e, sumMV, Finset.sum_apply]
  have : ∀ K ∈ univ.filter (fun K => b K = j), (act d K (up (d K))ᴴ *ᵥ hF b F) x
      = ((x K : ℕ) : ℂ) * ((nr x : ℂ) * F (Function.update (kk b x) j (kk b x j - 1))) := fun K hK => by
    rw [dn_hF, (mem_filter.1 hK).2]
  rw [sum_congr rfl this, ← sum_mul, hF]
  simp only [kk, Nat.cast_sum]; ring

theorem hz_Bl (j : Fin 6) : Bl b d j 2 *ᵥ hF b F = hF b (fun k => ((DD b d j : ℂ) / 2 - k j) * F k) := by
  funext x
  have h : ∀ K ∈ univ.filter (fun K => b K = j), (Jop d K 2 *ᵥ hF b F) x = ((d K : ℂ) / 2 - (x K : ℕ)) * hF b F x :=
    fun K _ => act_hz K _ x
  rw [Bl, sumMV, Finset.sum_apply, sum_congr rfl h, ← sum_mul, sum_sub_distrib, ← sum_div]
  simp only [hF, DD, kk, Nat.cast_sum]; ring

theorem Bl_comm {j l : Fin 6} (h : j ≠ l) (a c : Fin 3) : Bl b d j a * Bl b d l c = Bl b d l c * Bl b d j a := by
  unfold Bl
  rw [sum_mul_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun K hK => sum_congr rfl fun L hL => Jop_comm d (fun e => h ?_) _ _
  rw [← (mem_filter.1 hL).2, ← (mem_filter.1 hK).2, e]

theorem Bl_herm (j : Fin 6) (a : Fin 3) : (Bl b d j a)ᴴ = Bl b d j a := by
  unfold Bl; rw [conjTranspose_sum]; exact sum_congr rfl fun K _ => Jop_herm d K a

theorem su2_sum (s : Finset (Fin N)) : Su2 (fun a => ∑ K ∈ s, Jop d K a) := by
  induction s using Finset.induction_on with
  | empty => constructor <;> simp
  | insert K s hK ih =>
    simp only [sum_insert hK]
    exact (Jop_su2 d K).add ih fun i j => by
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun L hL => Jop_comm d (fun e => hK (by rw [← e]; exact hL)) i j

theorem Bl_su2 (j : Fin 6) : Su2 (Bl b d j) := su2_sum _

theorem Bl_cas (j : Fin 6) : dot (Bl b d j) (Bl b d j) *ᵥ hF b F = ((((DD b d j : ℂ) + 1) / 2) ^ 2 - 1 / 4) • hF b F := by
  rw [cas_eq (Bl_su2 b j), add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, pl_Bl, mi_Bl, hz_Bl, hz_Bl]
  funext x
  simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, Function.update_idem]
  by_cases h : kk b x j = 0
  · rw [h]; push_cast; ring
  · rw [show kk b x j - 1 + 1 = kk b x j by omega, Function.update_eq_self, Nat.cast_sub (by omega : 1 ≤ kk b x j)]
    push_cast; ring

/-- amplitudes of the vector of highest weight in the product of two spins `D/2`, `D'/2` -/
noncomputable def gg (D D' r p c : ℕ) : ℂ := if p + c = r then (-1) ^ p * ((D - p).factorial : ℂ) * ((D' - c).factorial : ℂ) else 0

theorem gg_up {D D' r : ℕ} (h1 : r ≤ D) (h2 : r ≤ D') (p c : ℕ) :
    ((D : ℂ) - p) * gg D D' r (p + 1) c + ((D' : ℂ) - c) * gg D D' r p (c + 1) = 0 := by
  unfold gg
  by_cases h : p + c + 1 = r
  · rw [if_pos (by omega), if_pos (by omega)]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le (show p + 1 ≤ D by omega)
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ D' by omega)
    rw [show p + 1 + q - (p + 1) = q by omega, show p + 1 + q - p = q + 1 by omega,
      show c + 1 + q' - (c + 1) = q' by omega, show c + 1 + q' - c = q' + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  · rw [if_neg (by omega), if_neg (by omega)]; ring

/-- blocks `0,1,5` and `2,3,4` each coupled to total spin `3/2`, both in the state of highest weight -/
noncomputable def F0 (D : Fin 6 → ℕ) (r r' : ℕ) (k : Fin 6 → ℕ) : ℂ :=
  (if k 0 = 0 then 1 else 0) * (if k 2 = 0 then 1 else 0) * gg (D 1) (D 5) r (k 1) (k 5) * gg (D 3) (D 4) r' (k 3) (k 4)

variable {b} {r r' : ℕ}

theorem hw_pl1 (h1 : r ≤ DD b d 1) (h5 : r ≤ DD b d 5) :
    pl (fun a => Bl b d 0 a + (Bl b d 1 a + Bl b d 5 a)) *ᵥ hF b (F0 (DD b d) r r') = 0 := by
  have e : pl (fun a => Bl b d 0 a + (Bl b d 1 a + Bl b d 5 a)) = pl (Bl b d 0) + (pl (Bl b d 1) + pl (Bl b d 5)) := by
    unfold pl; module
  rw [e, add_mulVec, add_mulVec, pl_Bl, pl_Bl, pl_Bl]
  funext x
  simp only [hF, F0, Pi.add_apply, Pi.zero_apply, Function.update_apply, Fin.reduceEq, if_true, if_false, Nat.succ_ne_zero, zero_mul, mul_zero,
    zero_add]
  linear_combination ((nr x : ℂ) * (if kk b x 0 = 0 then 1 else 0) * (if kk b x 2 = 0 then 1 else 0)
    * gg (DD b d 3) (DD b d 4) r' (kk b x 3) (kk b x 4)) * gg_up h1 h5 (kk b x 1) (kk b x 5)

theorem hw_pl2 (h3 : r' ≤ DD b d 3) (h4 : r' ≤ DD b d 4) :
    pl (fun a => Bl b d 2 a + (Bl b d 3 a + Bl b d 4 a)) *ᵥ hF b (F0 (DD b d) r r') = 0 := by
  have e : pl (fun a => Bl b d 2 a + (Bl b d 3 a + Bl b d 4 a)) = pl (Bl b d 2) + (pl (Bl b d 3) + pl (Bl b d 4)) := by
    unfold pl; module
  rw [e, add_mulVec, add_mulVec, pl_Bl, pl_Bl, pl_Bl]
  funext x
  simp only [hF, F0, Pi.add_apply, Pi.zero_apply, Function.update_apply, Fin.reduceEq, if_true, if_false, Nat.succ_ne_zero, zero_mul, mul_zero,
    zero_add]
  linear_combination ((nr x : ℂ) * (if kk b x 0 = 0 then 1 else 0) * (if kk b x 2 = 0 then 1 else 0)
    * gg (DD b d 1) (DD b d 5) r (kk b x 1) (kk b x 5)) * gg_up h3 h4 (kk b x 3) (kk b x 4)

theorem hw_z1 (h0 : DD b d 0 = 1) (h : DD b d 1 + DD b d 5 = 2 * r + 2) :
    (Bl b d 0 2 + (Bl b d 1 2 + Bl b d 5 2)) *ᵥ hF b (F0 (DD b d) r r') = (3 / 2 : ℂ) • hF b (F0 (DD b d) r r') := by
  rw [add_mulVec, add_mulVec, hz_Bl, hz_Bl, hz_Bl]
  funext x
  simp only [hF, F0, gg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h' : (DD b d 1 : ℂ) + DD b d 5 = 2 * r + 2 := by exact_mod_cast h
  by_cases k0 : kk b x 0 = 0
  · by_cases k1 : kk b x 1 + kk b x 5 = r
    · have k1' : (kk b x 1 : ℂ) + kk b x 5 = r := by exact_mod_cast k1
      rw [if_pos k0, if_pos k1, k0, h0]
      generalize (kk b x 1 : ℂ) = s at *
      generalize (DD b d 1 : ℂ) = t at *
      obtain rfl : s = r - kk b x 5 := by linear_combination k1'
      obtain rfl : t = 2 * r + 2 - DD b d 5 := by linear_combination h'
      push_cast; ring
    · rw [if_neg k1]; ring
  · rw [if_neg k0]; ring

theorem hw_z2 (h0 : DD b d 2 = 1) (h : DD b d 3 + DD b d 4 = 2 * r' + 2) :
    (Bl b d 2 2 + (Bl b d 3 2 + Bl b d 4 2)) *ᵥ hF b (F0 (DD b d) r r') = (3 / 2 : ℂ) • hF b (F0 (DD b d) r r') := by
  rw [add_mulVec, add_mulVec, hz_Bl, hz_Bl, hz_Bl]
  funext x
  simp only [hF, F0, gg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h' : (DD b d 3 : ℂ) + DD b d 4 = 2 * r' + 2 := by exact_mod_cast h
  by_cases k0 : kk b x 2 = 0
  · by_cases k1 : kk b x 3 + kk b x 4 = r'
    · have k1' : (kk b x 3 : ℂ) + kk b x 4 = r' := by exact_mod_cast k1
      rw [if_pos k0, if_pos k1, k0, h0]
      generalize (kk b x 3 : ℂ) = s at *
      generalize (DD b d 3 : ℂ) = t at *
      obtain rfl : s = r' - kk b x 4 := by linear_combination k1'
      obtain rfl : t = 2 * r' + 2 - DD b d 4 := by linear_combination h'
      push_cast; ring
    · rw [if_neg k1]; ring
  · rw [if_neg k0]; ring

theorem hw_ne (x : Idx d) (h0 : kk b x 0 = 0) (h2 : kk b x 2 = 0) (h1 : kk b x 1 + kk b x 5 = r) (h3 : kk b x 3 + kk b x 4 = r') :
    hF (d := d) b (F0 (DD b d) r r') ≠ 0 := by
  intro h
  have := congrFun h x
  have hn : nr x ≠ 0 := prod_ne_zero_iff.2 fun K _ =>
    (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 (x K).2))).ne'
  simp [hF, F0, gg, h0, h1, h2, h3, hn, Nat.factorial_ne_zero] at this
end block

end QGVol
#print axioms QGVol.hw_ne
#print axioms QGVol.Bl_cas
