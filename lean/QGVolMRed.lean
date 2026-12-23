import QGVolMAlg
import QGVolMain

/-! # Removing the last edge at `5 + m` edges, when the edges `5, 6, …` lie close together on a small arc -/

namespace QGVol
open Complex Matrix Finset

section ring
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem triple_sum {κ : Type*} (s : Finset κ) (P Q : Fin 3 → R) (Z : κ → Fin 3 → R) :
    triple P Q (fun a => ∑ L ∈ s, Z L a) = ∑ L ∈ s, triple P Q (Z L) := by
  simp only [triple, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]

theorem triple_sum₁ {κ : Type*} (s : Finset κ) (P Q : Fin 3 → R) (Z : κ → Fin 3 → R) :
    triple (fun a => ∑ L ∈ s, Z L a) P Q = ∑ L ∈ s, triple (Z L) P Q := by
  simp only [triple, sum_mul, ← sum_add_distrib]

/-- `A × B` -/
def cross (A B : Fin 3 → R) : Fin 3 → R := ![A 1 * B 2 - A 2 * B 1, A 2 * B 0 - A 0 * B 2, A 0 * B 1 - A 1 * B 0]

theorem dot_cross (A B C : Fin 3 → R) : dot (cross A B) C = triple A B C := by
  change (A 1 * B 2 - A 2 * B 1) * C 0 + (A 2 * B 0 - A 0 * B 2) * C 1 + (A 0 * B 1 - A 1 * B 0) * C 2 = _
  unfold triple; noncomm_ring

theorem dot_add₁ (P Q S : Fin 3 → R) : dot (fun i => P i + Q i) S = dot P S + dot Q S := by
  simp only [dot, add_mul]; abel

theorem dot_sum {κ : Type*} (s : Finset κ) (P : Fin 3 → R) (Z : κ → Fin 3 → R) :
    dot P (fun a => ∑ L ∈ s, Z L a) = ∑ L ∈ s, dot P (Z L) := by
  simp only [dot, mul_sum, ← sum_add_distrib]

/-- sum over ordered triples below `n` -/
def S3 {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) : M :=
  ∑ K ∈ range n, ∑ L ∈ range n, ∑ O ∈ range n, if K < L ∧ L < O then F K L O else 0
/-- sum over ordered pairs below `n` -/
def S2 {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → ℕ → M) : M := ∑ K ∈ range n, ∑ L ∈ range n, if K < L then G K L else 0

theorem S2_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (G : ℕ → ℕ → M) : S2 (n + 1) G = S2 n G + ∑ K ∈ range n, G K n := by
  have h1 : ∑ L ∈ range (n + 1), (if n < L then G n L else 0) = 0 :=
    sum_eq_zero fun L hL => if_neg (by have := mem_range.1 hL; omega)
  unfold S2
  rw [sum_range_succ, h1, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun K hK => ?_
  rw [sum_range_succ, if_pos (mem_range.1 hK)]

theorem S3_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (F : ℕ → ℕ → ℕ → M) :
    S3 (n + 1) F = S3 n F + S2 n (fun K L => F K L n) := by
  have h1 : ∑ L ∈ range (n + 1), ∑ O ∈ range (n + 1), (if n < L ∧ L < O then F n L O else 0) = 0 :=
    sum_eq_zero fun L hL => sum_eq_zero fun O _ => if_neg (by have := mem_range.1 hL; omega)
  unfold S3 S2
  rw [sum_range_succ, h1, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun K hK => ?_
  have h2 : ∑ O ∈ range (n + 1), (if K < n ∧ n < O then F K n O else 0) = 0 :=
    sum_eq_zero fun O hO => if_neg (by have := mem_range.1 hO; omega)
  rw [sum_range_succ, h2, add_zero, ← sum_add_distrib]
  refine sum_congr rfl fun L hL => ?_
  rw [sum_range_succ]
  simp only [mem_range.1 hL, and_true]

variable (J : ℕ → Fin 3 → R)
/-- total angular momentum of the edges `5, …, 4 + m` -/
def Pm (m : ℕ) (a : Fin 3) : R := ∑ i ∈ range m, J (5 + i) a
/-- `Σ_{i<j} J_i × J_j` over the edges `5, …, 4 + m` -/
def Wm : ℕ → Fin 3 → R
  | 0 => fun _ => 0
  | m + 1 => fun a => Wm m a + cross (Pm J m) (J (5 + m)) a
/-- `Σ_{i<j<k} (J_i × J_j)·J_k` over the edges `5, …, 4 + m` -/
def Cm : ℕ → R
  | 0 => 0
  | m + 1 => Cm m + dot (Wm J m) (J (5 + m))

variable {J} (hs : ∀ K, Su2 (J K)) (hc : ∀ K L, K ≠ L → ∀ i j, J K i * J L j = J L j * J K i)
include hc

theorem Pm_comm {m L : ℕ} (h : L < 5 ∨ 5 + m ≤ L) (i j : Fin 3) : Pm J m i * J L j = J L j * Pm J m i := by
  unfold Pm
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun k hk => hc _ _ (by have := mem_range.1 hk; omega) i j

include hs
theorem Pm_su2 : ∀ m, Su2 (Pm J m)
  | 0 => by constructor <;> simp [Pm]
  | m + 1 => by
    have h : Pm J (m + 1) = fun a => Pm J m a + J (5 + m) a := by funext a; exact sum_range_succ _ _
    rw [h]
    exact (Pm_su2 m).add (hs _) fun i j => (Pm_comm hc (Or.inr le_rfl) j i).symm

theorem Wm_Pm (m : ℕ) : dot (Wm J m) (Pm J m) = Cm J m := by
  induction m with
  | zero => simp [dot, Wm, Cm]
  | succ m ih =>
    have h : Pm J (m + 1) = fun a => Pm J m a + J (5 + m) a := by funext a; exact sum_range_succ _ _
    have h2 := triple_self (Pm_su2 hs hc m) (hs (5 + m)) (fun i j => (Pm_comm hc (Or.inr le_rfl) j i).symm)
    rw [h, Cm, ← ih, dot_add]
    change dot (fun a => Wm J m a + cross (Pm J m) (J (5 + m)) a) _ + dot (fun a => Wm J m a + cross (Pm J m) (J (5 + m)) a) _ = _
    rw [dot_add₁, dot_add₁, dot_cross, dot_cross]
    linear_combination (norm := abel) h2

variable {e : ℕ → ℕ → ℕ → ℂ} {e' : ℕ → ℕ → ℂ} {M : ℕ} (h1 : ∀ i j k, i < j → j < k → k < M → e (5 + i) (5 + j) (5 + k) = 1)
  (h2 : ∀ q i j, q < 5 → i < j → j < M → e q (5 + i) (5 + j) = 1) (h3 : ∀ q r i, q < r → r < 5 → i < M → e q r (5 + i) = e' q r)
include h1 h2 h3

omit hs in
theorem split2 (b : ℕ) (hb : b < M) : ∀ m, m ≤ b → S2 (5 + m) (fun K L => e K L (5 + b) • triple (J K) (J L) (J (5 + b)))
    = S2 5 (fun q r => e' q r • triple (J q) (J r) (J (5 + b))) + ∑ q ∈ range 5, triple (J q) (Pm J m) (J (5 + b))
      + dot (Wm J m) (J (5 + b)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have : ∀ q, triple (J q) (Pm J 0) (J (5 + b)) = 0 := fun q => by simp [triple, Pm]
    simp only [this, sum_const_zero, add_zero]
    rw [show dot (Wm J 0) (J (5 + b)) = 0 by simp [dot, Wm], add_zero]
    unfold S2
    refine sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
    beta_reduce
    split_ifs with h
    · rw [h3 q r b h (mem_range.1 hr) hb]
    · rfl
  | succ m ih =>
    intro hm
    have g : ∀ q, triple (J q) (Pm J (m + 1)) (J (5 + b)) = triple (J q) (Pm J m) (J (5 + b)) + triple (J q) (J (5 + m)) (J (5 + b)) := by
      intro q
      have h : Pm J (m + 1) = fun a => Pm J m a + J (5 + m) a := by funext a; exact sum_range_succ _ _
      rw [h, triple_add₂]
    have g2 : dot (Wm J (m + 1)) (J (5 + b)) = dot (Wm J m) (J (5 + b)) + triple (Pm J m) (J (5 + m)) (J (5 + b)) := by
      rw [← dot_cross, ← dot_add₁]; rfl
    have g3 : ∑ K ∈ range (5 + m), e K (5 + m) (5 + b) • triple (J K) (J (5 + m)) (J (5 + b))
        = ∑ q ∈ range 5, triple (J q) (J (5 + m)) (J (5 + b)) + triple (Pm J m) (J (5 + m)) (J (5 + b)) := by
      rw [sum_range_add, show triple (Pm J m) (J (5 + m)) (J (5 + b)) = ∑ i ∈ range m, triple (J (5 + i)) (J (5 + m)) (J (5 + b)) from
        triple_sum₁ (range m) _ _ (fun i => J (5 + i))]
      congr 1
      · exact sum_congr rfl fun q hq => by rw [h2 q m b (mem_range.1 hq) (by omega) hb, one_smul]
      · exact sum_congr rfl fun i hi => by rw [h1 i m b (mem_range.1 hi) (by omega) hb, one_smul]
    rw [← add_assoc, S2_succ, ih (by omega), g3, sum_congr rfl fun q _ => g q, sum_add_distrib, g2]
    abel

/-- the operator `Σ e(KLO) J_K·(J_L×J_O)` of `5 + m` edges -/
theorem split3 (m : ℕ) (hm : m ≤ M) : S3 (5 + m) (fun K L O => e K L O • triple (J K) (J L) (J O))
    = S3 5 (fun K L O => e K L O • triple (J K) (J L) (J O)) + S2 5 (fun q r => e' q r • triple (J q) (J r) (Pm J m))
      + dot (Wm J m) (fun a => (∑ q ∈ range 5, J q a) + Pm J m a) := by
  rw [dot_add, Wm_Pm hs hc, ← add_assoc]
  induction m with
  | zero =>
    have : ∀ q r, triple (J q) (J r) (Pm J 0) = 0 := fun q r => by simp [triple, Pm]
    simp [this, S2, Wm, Cm, dot]
  | succ m ih =>
    have h : Pm J (m + 1) = fun a => Pm J m a + J (5 + m) a := by funext a; exact sum_range_succ _ _
    have g1 : S2 5 (fun q r => e' q r • triple (J q) (J r) (Pm J (m + 1)))
        = S2 5 (fun q r => e' q r • triple (J q) (J r) (Pm J m)) + S2 5 (fun q r => e' q r • triple (J q) (J r) (J (5 + m))) := by
      unfold S2
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      beta_reduce
      split_ifs
      · rw [h, triple_add, smul_add]
      · rw [add_zero]
    have g2 : dot (Wm J (m + 1)) (fun a => ∑ q ∈ range 5, J q a)
        = dot (Wm J m) (fun a => ∑ q ∈ range 5, J q a) + ∑ q ∈ range 5, triple (J q) (Pm J m) (J (5 + m)) := by
      have : dot (Wm J (m + 1)) (fun a => ∑ q ∈ range 5, J q a)
          = dot (Wm J m) (fun a => ∑ q ∈ range 5, J q a) + dot (cross (Pm J m) (J (5 + m))) (fun a => ∑ q ∈ range 5, J q a) := by
        rw [← dot_add₁]; rfl
      rw [this, dot_sum _ (cross (Pm J m) (J (5 + m)))]
      congr 1
      refine sum_congr rfl fun q hq => ?_
      have hq := mem_range.1 hq
      rw [dot_cross, triple_cyc (fun i j => Pm_comm hc (Or.inl hq) i j) (fun i j => hc _ _ (by omega) i j)]
    rw [← add_assoc, S3_succ, ih (by omega), split2 hc h1 h2 h3 m (by omega) m le_rfl, g1, g2, Cm]
    abel

omit hs hc h1 h2 h3 in
theorem five (J : ℕ → Fin 3 → R) (P : Fin 3 → R) (e : ℕ → ℕ → ℕ → ℂ) (e' : ℕ → ℕ → ℂ) :
    S3 5 (fun K L O => e K L O • triple (J K) (J L) (J O)) + S2 5 (fun q r => e' q r • triple (J q) (J r) P)
    = e 0 1 2 • triple (J 0) (J 1) (J 2) + e 0 1 3 • triple (J 0) (J 1) (J 3) + e 0 1 4 • triple (J 0) (J 1) (J 4)
      + e 0 2 3 • triple (J 0) (J 2) (J 3) + e 0 2 4 • triple (J 0) (J 2) (J 4) + e 0 3 4 • triple (J 0) (J 3) (J 4)
      + e 1 2 3 • triple (J 1) (J 2) (J 3) + e 1 2 4 • triple (J 1) (J 2) (J 4) + e 1 3 4 • triple (J 1) (J 3) (J 4)
      + e 2 3 4 • triple (J 2) (J 3) (J 4) + (e' 0 1 • triple (J 0) (J 1) P + e' 0 2 • triple (J 0) (J 2) P
      + e' 0 3 • triple (J 0) (J 3) P + e' 0 4 • triple (J 0) (J 4) P + e' 1 2 • triple (J 1) (J 2) P
      + e' 1 3 • triple (J 1) (J 3) P + e' 1 4 • triple (J 1) (J 4) P + e' 2 3 • triple (J 2) (J 3) P
      + e' 2 4 • triple (J 2) (J 4) P + e' 3 4 • triple (J 3) (J 4) P) := by
  simp (decide := true) only [S3, S2, sum_range_succ, sum_range_zero, if_true, if_false, add_zero, zero_add]
  simp only [add_assoc]
end ring

section mat
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Fin 6 → Fin 3 → Matrix ι ι ℂ} (hs : ∀ K, Su2 (A K)) (hc : ∀ K L, K ≠ L → ∀ i j, A K i * A L j = A L j * A K i)
include hs hc

/-- six angular momenta with sum zero on `v`: if `τ(KLO5) = e(KLO) - e(KL5) + e(KO5) - e(LO5)` is `2s` for `KLO = 012, 013, 014`,
`2s'` for `234` and `0` for the others, then `Q v = -2 s J_0·(J_1×J_5) v + 2 s' J_2·(J_3×J_4) v` -/
theorem reduce6 {v : ι → ℂ} (hv : ∀ a, (∑ K, A K a) *ᵥ v = 0) (c : Fin 6 → Fin 6 → Fin 6 → ℂ) {s s' : ℂ}
    (h012 : c 0 1 2 - c 0 1 5 + c 0 2 5 - c 1 2 5 = 2 * s) (h013 : c 0 1 3 - c 0 1 5 + c 0 3 5 - c 1 3 5 = 2 * s)
    (h014 : c 0 1 4 - c 0 1 5 + c 0 4 5 - c 1 4 5 = 2 * s) (h023 : c 0 2 3 - c 0 2 5 + c 0 3 5 - c 2 3 5 = 0)
    (h024 : c 0 2 4 - c 0 2 5 + c 0 4 5 - c 2 4 5 = 0) (h034 : c 0 3 4 - c 0 3 5 + c 0 4 5 - c 3 4 5 = 0)
    (h123 : c 1 2 3 - c 1 2 5 + c 1 3 5 - c 2 3 5 = 0) (h124 : c 1 2 4 - c 1 2 5 + c 1 4 5 - c 2 4 5 = 0)
    (h134 : c 1 3 4 - c 1 3 5 + c 1 4 5 - c 3 4 5 = 0) (h234 : c 2 3 4 - c 2 3 5 + c 2 4 5 - c 3 4 5 = 2 * s') :
    (c 0 1 2 • triple (A 0) (A 1) (A 2) + c 0 1 3 • triple (A 0) (A 1) (A 3) + c 0 1 4 • triple (A 0) (A 1) (A 4)
      + c 0 2 3 • triple (A 0) (A 2) (A 3) + c 0 2 4 • triple (A 0) (A 2) (A 4) + c 0 3 4 • triple (A 0) (A 3) (A 4)
      + c 1 2 3 • triple (A 1) (A 2) (A 3) + c 1 2 4 • triple (A 1) (A 2) (A 4) + c 1 3 4 • triple (A 1) (A 3) (A 4)
      + c 2 3 4 • triple (A 2) (A 3) (A 4) + (c 0 1 5 • triple (A 0) (A 1) (A 5) + c 0 2 5 • triple (A 0) (A 2) (A 5)
      + c 0 3 5 • triple (A 0) (A 3) (A 5) + c 0 4 5 • triple (A 0) (A 4) (A 5) + c 1 2 5 • triple (A 1) (A 2) (A 5)
      + c 1 3 5 • triple (A 1) (A 3) (A 5) + c 1 4 5 • triple (A 1) (A 4) (A 5) + c 2 3 5 • triple (A 2) (A 3) (A 5)
      + c 2 4 5 • triple (A 2) (A 4) (A 5) + c 3 4 5 • triple (A 3) (A 4) (A 5))) *ᵥ v
      = (-(2 * s)) • triple (A 0) (A 1) (A 5) *ᵥ v + (2 * s') • triple (A 2) (A 3) (A 4) *ᵥ v := by
  have Z : ∀ K L, K ≠ L → triple (A K) (A L) (A 0) *ᵥ v + triple (A K) (A L) (A 1) *ᵥ v + triple (A K) (A L) (A 2) *ᵥ v
      + triple (A K) (A L) (A 3) *ᵥ v + triple (A K) (A L) (A 4) *ᵥ v + triple (A K) (A L) (A 5) *ᵥ v
      - (triple (A K) (A L) (A K) *ᵥ v + triple (A K) (A L) (A L) *ᵥ v) = 0 := by
    intro K L h
    have h1 := triple_kill (A K) (A L) (fun a => ∑ M, A M a) hv
    rw [triple_sum, Fin.sum_univ_six] at h1
    have h2 := congrArg (· *ᵥ v) (triple_self (hs K) (hs L) (hc L K h.symm))
    simp only [add_mulVec, zero_mulVec] at h1 h2
    rw [h1, h2, sub_zero]
  have tw : ∀ K L M, L ≠ M → triple (A K) (A M) (A L) *ᵥ v = -(triple (A K) (A L) (A M) *ᵥ v) := fun K L M h => by
    rw [triple_swap (hc M L h.symm), neg_mulVec]
  have cy : ∀ K L M, K ≠ L → K ≠ M → triple (A L) (A M) (A K) *ᵥ v = triple (A K) (A L) (A M) *ᵥ v := fun K L M h h' => by
    rw [triple_cyc (hc L K h.symm) (hc M K h'.symm)]
  have z01 := Z 0 1 (by decide)
  have z02 := Z 0 2 (by decide)
  have z03 := Z 0 3 (by decide)
  have z04 := Z 0 4 (by decide)
  have z12 := Z 1 2 (by decide)
  have z13 := Z 1 3 (by decide)
  have z14 := Z 1 4 (by decide)
  have z23 := Z 2 3 (by decide)
  have z24 := Z 2 4 (by decide)
  have z34 := Z 3 4 (by decide)
  rw [tw 0 1 2 (by decide)] at z02
  rw [tw 0 1 3 (by decide), tw 0 2 3 (by decide)] at z03
  rw [tw 0 1 4 (by decide), tw 0 2 4 (by decide), tw 0 3 4 (by decide)] at z04
  rw [cy 0 1 2 (by decide) (by decide)] at z12
  rw [cy 0 1 3 (by decide) (by decide), tw 1 2 3 (by decide)] at z13
  rw [cy 0 1 4 (by decide) (by decide), tw 1 2 4 (by decide), tw 1 3 4 (by decide)] at z14
  rw [cy 0 2 3 (by decide) (by decide), cy 1 2 3 (by decide) (by decide)] at z23
  rw [cy 0 2 4 (by decide) (by decide), cy 1 2 4 (by decide) (by decide), tw 2 3 4 (by decide)] at z24
  rw [cy 0 3 4 (by decide) (by decide), cy 1 3 4 (by decide) (by decide), cy 2 3 4 (by decide) (by decide)] at z34
  simp only [add_mulVec, smul_mulVec]
  linear_combination (norm := module) (c 0 1 5 + 2 * s) • z01 + c 0 2 5 • z02 + c 0 3 5 • z03 + c 0 4 5 • z04 + c 1 2 5 • z12
    + c 1 3 5 • z13 + c 1 4 5 • z14 + c 2 3 5 • z23 + c 2 4 5 • z24 + c 3 4 5 • z34
    + h012 • (triple (A 0) (A 1) (A 2) *ᵥ v) + h013 • (triple (A 0) (A 1) (A 3) *ᵥ v) + h014 • (triple (A 0) (A 1) (A 4) *ᵥ v)
    + h023 • (triple (A 0) (A 2) (A 3) *ᵥ v) + h024 • (triple (A 0) (A 2) (A 4) *ᵥ v) + h034 • (triple (A 0) (A 3) (A 4) *ᵥ v)
    + h123 • (triple (A 1) (A 2) (A 3) *ᵥ v) + h124 • (triple (A 1) (A 2) (A 4) *ᵥ v) + h134 • (triple (A 1) (A 3) (A 4) *ᵥ v)
    + h234 • (triple (A 2) (A 3) (A 4) *ᵥ v)
end mat

end QGVol
#print axioms QGVol.split3
#print axioms QGVol.reduce6
