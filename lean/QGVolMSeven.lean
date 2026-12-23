import QGVolMFinal
import QGVolAll

/-! # Seven edges: two triples `0,1,2` and `3,4,5` and one edge `6` that couples them

`reduce7`: the operator of a seven-valent vertex with only these two triples; `exists_eig7`: common eigenvectors with chosen signs, both
triples coupled to spin `3/2` and the edge `6` of spin `1`. -/

namespace QGVol
open Complex Matrix Finset

theorem S2_zero {M : Type*} [AddCommMonoid M] (G : ℕ → ℕ → M) : S2 0 G = 0 := by simp [S2]
theorem S3_zero {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → ℕ → M) : S3 0 F = 0 := by simp [S3]

theorem lin7 {V : Type*} [AddCommGroup V] [Module ℂ V] (f : ℕ → ℕ → ℕ → V) (c : ℕ → ℕ → ℕ → ℂ) {s s' : ℂ}
    (z01 : f 0 1 2 + f 0 1 3 + f 0 1 4 + f 0 1 5 + f 0 1 6 = 0)
    (z02 : -f 0 1 2 + f 0 2 3 + f 0 2 4 + f 0 2 5 + f 0 2 6 = 0)
    (z03 : -f 0 1 3 - f 0 2 3 + f 0 3 4 + f 0 3 5 + f 0 3 6 = 0)
    (z04 : -f 0 1 4 - f 0 2 4 - f 0 3 4 + f 0 4 5 + f 0 4 6 = 0)
    (z05 : -f 0 1 5 - f 0 2 5 - f 0 3 5 - f 0 4 5 + f 0 5 6 = 0)
    (z12 : f 0 1 2 + f 1 2 3 + f 1 2 4 + f 1 2 5 + f 1 2 6 = 0)
    (z13 : f 0 1 3 - f 1 2 3 + f 1 3 4 + f 1 3 5 + f 1 3 6 = 0)
    (z14 : f 0 1 4 - f 1 2 4 - f 1 3 4 + f 1 4 5 + f 1 4 6 = 0)
    (z15 : f 0 1 5 - f 1 2 5 - f 1 3 5 - f 1 4 5 + f 1 5 6 = 0)
    (z23 : f 0 2 3 + f 1 2 3 + f 2 3 4 + f 2 3 5 + f 2 3 6 = 0)
    (z24 : f 0 2 4 + f 1 2 4 - f 2 3 4 + f 2 4 5 + f 2 4 6 = 0)
    (z25 : f 0 2 5 + f 1 2 5 - f 2 3 5 - f 2 4 5 + f 2 5 6 = 0)
    (z34 : f 0 3 4 + f 1 3 4 + f 2 3 4 + f 3 4 5 + f 3 4 6 = 0)
    (z35 : f 0 3 5 + f 1 3 5 + f 2 3 5 - f 3 4 5 + f 3 5 6 = 0)
    (z45 : f 0 4 5 + f 1 4 5 + f 2 4 5 + f 3 4 5 + f 4 5 6 = 0)
    (h012 : c 0 1 2 - c 0 1 6 + c 0 2 6 - c 1 2 6 = 2 * s)
    (h013 : c 0 1 3 - c 0 1 6 + c 0 3 6 - c 1 3 6 = 0)
    (h014 : c 0 1 4 - c 0 1 6 + c 0 4 6 - c 1 4 6 = 0)
    (h015 : c 0 1 5 - c 0 1 6 + c 0 5 6 - c 1 5 6 = 0)
    (h023 : c 0 2 3 - c 0 2 6 + c 0 3 6 - c 2 3 6 = 0)
    (h024 : c 0 2 4 - c 0 2 6 + c 0 4 6 - c 2 4 6 = 0)
    (h025 : c 0 2 5 - c 0 2 6 + c 0 5 6 - c 2 5 6 = 0)
    (h034 : c 0 3 4 - c 0 3 6 + c 0 4 6 - c 3 4 6 = 0)
    (h035 : c 0 3 5 - c 0 3 6 + c 0 5 6 - c 3 5 6 = 0)
    (h045 : c 0 4 5 - c 0 4 6 + c 0 5 6 - c 4 5 6 = 0)
    (h123 : c 1 2 3 - c 1 2 6 + c 1 3 6 - c 2 3 6 = 0)
    (h124 : c 1 2 4 - c 1 2 6 + c 1 4 6 - c 2 4 6 = 0)
    (h125 : c 1 2 5 - c 1 2 6 + c 1 5 6 - c 2 5 6 = 0)
    (h134 : c 1 3 4 - c 1 3 6 + c 1 4 6 - c 3 4 6 = 0)
    (h135 : c 1 3 5 - c 1 3 6 + c 1 5 6 - c 3 5 6 = 0)
    (h145 : c 1 4 5 - c 1 4 6 + c 1 5 6 - c 4 5 6 = 0)
    (h234 : c 2 3 4 - c 2 3 6 + c 2 4 6 - c 3 4 6 = 0)
    (h235 : c 2 3 5 - c 2 3 6 + c 2 5 6 - c 3 5 6 = 0)
    (h245 : c 2 4 5 - c 2 4 6 + c 2 5 6 - c 4 5 6 = 0)
    (h345 : c 3 4 5 - c 3 4 6 + c 3 5 6 - c 4 5 6 = 2 * s') :
    S3 7 (fun K L O => c K L O • f K L O) = (2 * s) • f 0 1 2 + (2 * s') • f 3 4 5 := by
  simp only [S3_succ, S2_succ, sum_range_succ, sum_range_zero, S3_zero, S2_zero, zero_add]
  linear_combination (norm := module) c 0 1 6 • z01 + c 0 2 6 • z02 + c 0 3 6 • z03 + c 0 4 6 • z04 + c 0 5 6 • z05 + c 1 2 6 • z12 + c 1 3 6 • z13 + c 1 4 6 • z14 + c 1 5 6 • z15 + c 2 3 6 • z23 + c 2 4 6 • z24 + c 2 5 6 • z25 + c 3 4 6 • z34 + c 3 5 6 • z35 + c 4 5 6 • z45
    + h012 • f 0 1 2 + h013 • f 0 1 3 + h014 • f 0 1 4 + h015 • f 0 1 5 + h023 • f 0 2 3
    + h024 • f 0 2 4 + h025 • f 0 2 5 + h034 • f 0 3 4 + h035 • f 0 3 5 + h045 • f 0 4 5
    + h123 • f 1 2 3 + h124 • f 1 2 4 + h125 • f 1 2 5 + h134 • f 1 3 4 + h135 • f 1 3 5
    + h145 • f 1 4 5 + h234 • f 2 3 4 + h235 • f 2 3 5 + h245 • f 2 4 5 + h345 • f 3 4 5

section red
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {J : ℕ → Fin 3 → Matrix ι ι ℂ} (hs : ∀ K, Su2 (J K)) (hc : ∀ K L, K ≠ L → ∀ i j, J K i * J L j = J L j * J K i)
include hs hc

/-- seven angular momenta with sum zero on `v`; `c` with `c(KLO) - c(KL6) + c(KO6) - c(LO6) = 2s, 2s'` for `KLO = 012, 345` and `0` else -/
theorem reduce7 {v : ι → ℂ} (hv : ∀ a, (∑ M ∈ range 7, J M a) *ᵥ v = 0) (c : ℕ → ℕ → ℕ → ℂ) {s s' : ℂ}
    (h : ∀ K L O, K < L → L < O → O < 6 → c K L O - c K L 6 + c K O 6 - c L O 6
      = if K = 0 ∧ L = 1 ∧ O = 2 then 2 * s else if K = 3 ∧ L = 4 ∧ O = 5 then 2 * s' else 0) :
    S3 7 (fun K L O => c K L O • triple (J K) (J L) (J O)) *ᵥ v = (2 * s) • triple (J 0) (J 1) (J 2) *ᵥ v + (2 * s') • triple (J 3) (J 4) (J 5) *ᵥ v := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℕ → ι → ℂ, ∀ K L O, triple (J K) (J L) (J O) *ᵥ v = f K L O := ⟨_, fun _ _ _ => rfl⟩
  have Z : ∀ K L, K ≠ L → f K L 0 + f K L 1 + f K L 2 + f K L 3 + f K L 4 + f K L 5 + f K L 6 - (f K L K + f K L L) = 0 := by
    intro K L h
    have h1 := triple_kill (J K) (J L) (fun a => ∑ M ∈ range 7, J M a) hv
    rw [triple_sum] at h1
    have h2 := congrArg (· *ᵥ v) (triple_self (hs K) (hs L) (hc L K h.symm))
    simp only [sum_range_succ, sum_range_zero, zero_add, add_mulVec, zero_mulVec, hf] at h1 h2
    rw [h1, h2, sub_zero]
  have tw : ∀ K L M, L ≠ M → f K M L = -(f K L M) := fun K L M h => by
    rw [← hf, ← hf, triple_swap (hc M L h.symm), neg_mulVec]
  have cy : ∀ K L M, K ≠ L → K ≠ M → f L M K = f K L M := fun K L M h h' => by
    rw [← hf, ← hf, triple_cyc (hc L K h.symm) (hc M K h'.symm)]
  have z01 := Z 0 1 (by decide)
  have z02 := Z 0 2 (by decide)
  rw [tw 0 1 2 (by decide)] at z02
  have z03 := Z 0 3 (by decide)
  rw [tw 0 1 3 (by decide), tw 0 2 3 (by decide)] at z03
  have z04 := Z 0 4 (by decide)
  rw [tw 0 1 4 (by decide), tw 0 2 4 (by decide), tw 0 3 4 (by decide)] at z04
  have z05 := Z 0 5 (by decide)
  rw [tw 0 1 5 (by decide), tw 0 2 5 (by decide), tw 0 3 5 (by decide), tw 0 4 5 (by decide)] at z05
  have z12 := Z 1 2 (by decide)
  rw [cy 0 1 2 (by decide) (by decide)] at z12
  have z13 := Z 1 3 (by decide)
  rw [cy 0 1 3 (by decide) (by decide), tw 1 2 3 (by decide)] at z13
  have z14 := Z 1 4 (by decide)
  rw [cy 0 1 4 (by decide) (by decide), tw 1 2 4 (by decide), tw 1 3 4 (by decide)] at z14
  have z15 := Z 1 5 (by decide)
  rw [cy 0 1 5 (by decide) (by decide), tw 1 2 5 (by decide), tw 1 3 5 (by decide), tw 1 4 5 (by decide)] at z15
  have z23 := Z 2 3 (by decide)
  rw [cy 0 2 3 (by decide) (by decide), cy 1 2 3 (by decide) (by decide)] at z23
  have z24 := Z 2 4 (by decide)
  rw [cy 0 2 4 (by decide) (by decide), cy 1 2 4 (by decide) (by decide), tw 2 3 4 (by decide)] at z24
  have z25 := Z 2 5 (by decide)
  rw [cy 0 2 5 (by decide) (by decide), cy 1 2 5 (by decide) (by decide), tw 2 3 5 (by decide), tw 2 4 5 (by decide)] at z25
  have z34 := Z 3 4 (by decide)
  rw [cy 0 3 4 (by decide) (by decide), cy 1 3 4 (by decide) (by decide), cy 2 3 4 (by decide) (by decide)] at z34
  have z35 := Z 3 5 (by decide)
  rw [cy 0 3 5 (by decide) (by decide), cy 1 3 5 (by decide) (by decide), cy 2 3 5 (by decide) (by decide), tw 3 4 5 (by decide)] at z35
  have z45 := Z 4 5 (by decide)
  rw [cy 0 4 5 (by decide) (by decide), cy 1 4 5 (by decide) (by decide), cy 2 4 5 (by decide) (by decide), cy 3 4 5 (by decide) (by decide)] at z45
  have e : S3 7 (fun K L O => c K L O • triple (J K) (J L) (J O)) *ᵥ v = S3 7 (fun K L O => c K L O • f K L O) := by
    simp only [S3_succ, S2_succ, sum_range_succ, sum_range_zero, S3_zero, S2_zero, zero_add, add_mulVec, smul_mulVec, hf]
  rw [e, hf, hf]
  exact lin7 f c (by linear_combination (norm := module) z01) (by linear_combination (norm := module) z02) (by linear_combination (norm := module) z03) (by linear_combination (norm := module) z04) (by linear_combination (norm := module) z05)
    (by linear_combination (norm := module) z12) (by linear_combination (norm := module) z13) (by linear_combination (norm := module) z14) (by linear_combination (norm := module) z15) (by linear_combination (norm := module) z23)
    (by linear_combination (norm := module) z24) (by linear_combination (norm := module) z25) (by linear_combination (norm := module) z34) (by linear_combination (norm := module) z35) (by linear_combination (norm := module) z45)
    (h 0 1 2 (by decide) (by decide) (by decide)) (h 0 1 3 (by decide) (by decide) (by decide)) (h 0 1 4 (by decide) (by decide) (by decide)) (h 0 1 5 (by decide) (by decide) (by decide))
    (h 0 2 3 (by decide) (by decide) (by decide)) (h 0 2 4 (by decide) (by decide) (by decide)) (h 0 2 5 (by decide) (by decide) (by decide)) (h 0 3 4 (by decide) (by decide) (by decide))
    (h 0 3 5 (by decide) (by decide) (by decide)) (h 0 4 5 (by decide) (by decide) (by decide)) (h 1 2 3 (by decide) (by decide) (by decide)) (h 1 2 4 (by decide) (by decide) (by decide))
    (h 1 2 5 (by decide) (by decide) (by decide)) (h 1 3 4 (by decide) (by decide) (by decide)) (h 1 3 5 (by decide) (by decide) (by decide)) (h 1 4 5 (by decide) (by decide) (by decide))
    (h 2 3 4 (by decide) (by decide) (by decide)) (h 2 3 5 (by decide) (by decide) (by decide)) (h 2 4 5 (by decide) (by decide) (by decide)) (h 3 4 5 (by decide) (by decide) (by decide))
end red

section couple
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem com_mi {C : Matrix ι ι ℂ} {K : Fin 3 → Matrix ι ι ℂ} (h : ∀ a, Commute C (K a)) : Commute C (mi K) :=
  (h 0).sub_right ((h 1).smul_right I)
theorem com_pl {C : Matrix ι ι ℂ} {K : Fin 3 → Matrix ι ι ℂ} (h : ∀ a, Commute C (K a)) : Commute C (pl K) :=
  (h 0).add_right ((h 1).smul_right I)

theorem eig_mi {C : Matrix ι ι ℂ} {K : Fin 3 → Matrix ι ι ℂ} (h : ∀ a, Commute C (K a)) {w : ι → ℂ} {c : ℂ} (hw : C *ᵥ w = c • w) :
    C *ᵥ (mi K *ᵥ w) = c • (mi K *ᵥ w) := by
  rw [mulVec_mulVec, (com_mi h).eq, ← mulVec_mulVec, hw, mulVec_smul]

/-- spins `3/2` and `1` in their highest states coupled to the highest state of spin `3/2` -/
theorem couple {K M : Fin 3 → Matrix ι ι ℂ} (hK : Su2 K) (hM : Su2 M) (hc : ∀ i j, Commute (M i) (K j)) {w : ι → ℂ} (hw : w ≠ 0)
    (e1 : pl K *ᵥ w = 0) (z1 : K 2 *ᵥ w = (3 / 2 : ℂ) • w) (e2 : pl M *ᵥ w = 0) (z2 : M 2 *ᵥ w = (1 : ℂ) • w) :
    ∃ u : ι → ℂ, u ≠ 0 ∧ pl (fun a => K a + M a) *ᵥ u = 0 ∧ (K 2 + M 2) *ᵥ u = (3 / 2 : ℂ) • u ∧
      ∀ (C : Matrix ι ι ℂ) (c : ℂ), (∀ a, Commute C (K a)) → (∀ a, Commute C (M a)) → C *ᵥ w = c • w → C *ᵥ u = c • u := by
  have a1 : pl K *ᵥ (mi K *ᵥ w) = (3 : ℂ) • w := by
    rw [mulVec_mulVec, pl_mi hK, add_mulVec, smul_mulVec, ← mulVec_mulVec, e1, mulVec_zero, z1]; module
  have a2 : pl M *ᵥ (mi M *ᵥ w) = (2 : ℂ) • w := by
    rw [mulVec_mulVec, pl_mi hM, add_mulVec, smul_mulVec, ← mulVec_mulVec, e2, mulVec_zero, z2]; module
  have a3 : pl M *ᵥ (mi K *ᵥ w) = 0 := by
    rw [eig_mi (c := 0) (fun a => (com_pl fun b => (hc b a).symm).symm) (by rw [e2, zero_smul]), zero_smul]
  have a4 : pl K *ᵥ (mi M *ᵥ w) = 0 := by
    rw [eig_mi (c := 0) (fun a => (com_pl fun b => hc a b).symm) (by rw [e1, zero_smul]), zero_smul]
  have b1 : K 2 *ᵥ (mi K *ᵥ w) = (1 / 2 : ℂ) • mi K *ᵥ w := by
    rw [mulVec_mulVec, hz_mi hK, sub_mulVec, ← mulVec_mulVec, z1, mulVec_smul]; module
  have b2 : M 2 *ᵥ (mi M *ᵥ w) = 0 := by
    rw [mulVec_mulVec, hz_mi hM, sub_mulVec, ← mulVec_mulVec, z2, mulVec_smul]; module
  have b3 : M 2 *ᵥ (mi K *ᵥ w) = (1 : ℂ) • mi K *ᵥ w := eig_mi (hc 2) z2
  have b4 : K 2 *ᵥ (mi M *ᵥ w) = (3 / 2 : ℂ) • mi M *ᵥ w := eig_mi (fun a => (hc a 2).symm) z1
  have e : pl (fun a => K a + M a) = pl K + pl M := by unfold pl; module
  refine ⟨(2 : ℂ) • mi K *ᵥ w - (3 : ℂ) • mi M *ᵥ w, fun h => ?_, ?_, ?_, fun C c h1 h2 h => ?_⟩
  · have := congrArg (pl M *ᵥ ·) h
    simp only [mulVec_sub, mulVec_smul, a2, a3, mulVec_zero, smul_zero, zero_sub, smul_smul, neg_eq_zero] at this
    exact hw ((smul_eq_zero.1 this).resolve_left (by norm_num))
  · rw [e, add_mulVec, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, a1, a2, a3, a4]; module
  · rw [add_mulVec, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_smul, b1, b2, b3, b4]; module
  · rw [mulVec_sub, mulVec_smul, mulVec_smul, eig_mi h1 h, eig_mi h2 h]; module
end couple

section seven
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ℕ → Fin 3 → Matrix ι ι ℂ} (hs : ∀ K, Su2 (A K)) (hc : ∀ K L, K ≠ L → ∀ i j, A K i * A L j = A L j * A K i)
include hs hc

theorem cas_commN (K L : ℕ) (a : Fin 3) : Commute (dot (A K) (A K)) (A L a) := by
  by_cases h : K = L
  · subst h; exact (hs K).casimir a
  · exact (commute_dot (fun j => hc L K (Ne.symm h) a j) (fun j => hc L K (Ne.symm h) a j)).symm

omit hs hc in
theorem cas_hw {K : Fin 3 → Matrix ι ι ℂ} (hK : Su2 K) {w : ι → ℂ} (e : pl K *ᵥ w = 0) (z : K 2 *ᵥ w = (3 / 2 : ℂ) • w) :
    dot K K *ᵥ w = ((2 : ℂ) ^ 2 - 1 / 4) • w := by
  rw [cas_eq hK, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, z, mulVec_smul, z, mulVec_zero]; module

theorem exists_eig7 (hh : ∀ K a, (A K a)ᴴ = A K a) (h0 : Half (A 0)) (h3 : Half (A 3)) {K K' : Fin 3 → Matrix ι ι ℂ}
    (kd : K = fun a => A 0 a + (A 1 a + A 2 a)) (kd' : K' = fun a => A 3 a + (A 4 a + A 5 a)) {p q p' q' α α' : ℂ} {w : ι → ℂ} (hw : w ≠ 0)
    (c1 : dot (A 1) (A 1) *ᵥ w = (p ^ 2 - 1 / 4) • w) (c2 : dot (A 2) (A 2) *ᵥ w = (q ^ 2 - 1 / 4) • w)
    (c4 : dot (A 4) (A 4) *ᵥ w = (p' ^ 2 - 1 / 4) • w) (c5 : dot (A 5) (A 5) *ᵥ w = (q' ^ 2 - 1 / 4) • w)
    (e1 : pl K *ᵥ w = 0) (z1 : K 2 *ᵥ w = (3 / 2 : ℂ) • w) (e2 : pl K' *ᵥ w = 0) (z2 : K' 2 *ᵥ w = (3 / 2 : ℂ) • w)
    (e6 : pl (A 6) *ᵥ w = 0) (z6 : A 6 2 *ᵥ w = (1 : ℂ) • w)
    (hα : α ^ 2 = ((p + q) ^ 2 - 2 ^ 2) * (2 ^ 2 - (p - q) ^ 2) / 16) (hα0 : α ≠ 0) (hg : 2 * p ^ 2 + 2 * q ^ 2 - 2 ^ 2 ≠ 0)
    (hα' : α' ^ 2 = ((p' + q') ^ 2 - 2 ^ 2) * (2 ^ 2 - (p' - q') ^ 2) / 16) (hα0' : α' ≠ 0)
    (hg' : 2 * p' ^ 2 + 2 * q' ^ 2 - 2 ^ 2 ≠ 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (∀ a, (∑ M ∈ range 7, A M a) *ᵥ v = 0) ∧ triple (A 0) (A 1) (A 2) *ᵥ v = α • v ∧
      triple (A 3) (A 4) (A 5) *ᵥ v = α' • v := by
  have hK : Su2 K := by
    rw [kd]
    exact (hs 0).add ((hs 1).add (hs 2) (hc 2 1 (by decide))) fun i j => by
      rw [add_mul, mul_add, hc 1 0 (by decide), hc 2 0 (by decide)]
  have hK' : Su2 K' := by
    rw [kd']
    exact (hs 3).add ((hs 4).add (hs 5) (hc 5 4 (by decide))) fun i j => by
      rw [add_mul, mul_add, hc 4 3 (by decide), hc 5 3 (by decide)]
  have cK : ∀ {X : Matrix ι ι ℂ}, (∀ a, Commute X (A 0 a)) → (∀ a, Commute X (A 1 a)) → (∀ a, Commute X (A 2 a)) → ∀ a, Commute X (K a) :=
    fun h0 h1 h2 a => by rw [kd]; exact (h0 a).add_right ((h1 a).add_right (h2 a))
  have cK' : ∀ {X : Matrix ι ι ℂ}, (∀ a, Commute X (A 3 a)) → (∀ a, Commute X (A 4 a)) → (∀ a, Commute X (A 5 a)) → ∀ a, Commute X (K' a) :=
    fun h0 h1 h2 a => by rw [kd']; exact (h0 a).add_right ((h1 a).add_right (h2 a))
  have LK : ∀ L, 2 < L → ∀ i a, Commute (A L i) (K a) := fun L hL i =>
    cK (hc L 0 (by omega) i) (hc L 1 (by omega) i) (hc L 2 (by omega) i)
  have LK' : ∀ L, L < 3 ∨ L = 6 → ∀ i a, Commute (A L i) (K' a) := fun L hL i =>
    cK' (hc L 3 (by omega) i) (hc L 4 (by omega) i) (hc L 5 (by omega) i)
  have KK : ∀ i a, Commute (K' i) (K a) := fun i =>
    cK (fun a => (LK' 0 (by omega) a i).symm) (fun a => (LK' 1 (by omega) a i).symm) (fun a => (LK' 2 (by omega) a i).symm)
  obtain ⟨w', hw', e', z', hC'⟩ := couple hK' (hs 6) (LK' 6 (by omega)) hw e2 z2 e6 z6
  have hM : Su2 (fun a => K' a + A 6 a) := hK'.add (hs 6) (LK' 6 (by omega))
  have e1' : pl K *ᵥ w' = 0 := by
    rw [hC' _ 0 (fun a => (com_pl fun b => KK a b).symm) (fun a => (com_pl fun b => LK 6 (by omega) a b).symm) (by rw [e1, zero_smul]), zero_smul]
  have z1' : K 2 *ᵥ w' = (3 / 2 : ℂ) • w' := hC' _ _ (fun a => (KK a 2).symm) (fun a => (LK 6 (by omega) a 2).symm) z1
  have hsum : ∀ a, ∑ M ∈ range 7, A M a = K a + (K' a + A 6 a) := fun a => by
    rw [kd, kd']; simp only [sum_range_succ, sum_range_zero, zero_add]; abel
  obtain ⟨u, hu0, hu, hC⟩ := singlet hK hM (fun i j => ((KK i j).add_left (LK 6 (by omega) i j)).eq) hw' e1' z1' e' z' (fun a => by
    rw [← hsum, conjTranspose_sum]; exact sum_congr rfl fun M _ => hh M a)
  have big : ∀ (C : Matrix ι ι ℂ) (c : ℂ), (∀ a, Commute C (K a)) → (∀ a, Commute C (K' a)) → (∀ a, Commute C (A 6 a)) → C *ᵥ w = c • w →
      C *ᵥ u = c • u := fun C c h1 h2 h3 h => hC C c h1 (fun a => (h2 a).add_right (h3 a)) (hC' C c h2 h3 h)
  have cu : ∀ (L : ℕ) (c : ℂ), dot (A L) (A L) *ᵥ w = c • w → dot (A L) (A L) *ᵥ u = c • u := fun L c h =>
    big _ c (cK (cas_commN hs hc L 0) (cas_commN hs hc L 1) (cas_commN hs hc L 2)) (cK' (cas_commN hs hc L 3) (cas_commN hs hc L 4)
      (cas_commN hs hc L 5)) (cas_commN hs hc L 6) h
  have k1 : dot K K *ᵥ u = ((2 : ℂ) ^ 2 - 1 / 4) • u := big _ _ hK.casimir (fun a => (commute_dot (KK a) (KK a)).symm)
    (fun a => (commute_dot (LK 6 (by omega) a) (LK 6 (by omega) a)).symm) (cas_hw hK e1 z1)
  have k2 : dot K' K' *ᵥ u = ((2 : ℂ) ^ 2 - 1 / 4) • u := big _ _ (fun a => (commute_dot (fun j => (KK j a).symm) (fun j => (KK j a).symm)).symm)
    hK'.casimir (fun a => (commute_dot (LK' 6 (by omega) a) (LK' 6 (by omega) a)).symm) (cas_hw hK' e2 z2)
  rw [kd] at k1
  obtain ⟨v1, h10, hX, h1C⟩ := sign_vec h0 (hs 1) (hs 2) (hc 1 0 (by decide)) (hc 2 0 (by decide)) (hc 2 1 (by decide)) hu0
    (cu 1 _ c1) (cu 2 _ c2) k1 hα hα0 hg
  have d1 : ∀ (L : ℕ) (c : ℂ), dot (A L) (A L) *ᵥ u = c • u → dot (A L) (A L) *ᵥ v1 = c • v1 := fun L c h =>
    h1C _ c (commute_dot (cas_commN hs hc L 0) (cas_commN hs hc L 1)) (commute_dot (cas_commN hs hc L 0) (cas_commN hs hc L 2)) h
  have e : ∀ L, L < 3 → ∀ a, Commute (dot K' K') (A L a) := fun L hL a => (commute_dot (LK' L (Or.inl hL) a) (LK' L (Or.inl hL) a)).symm
  have k3 := h1C _ _ (commute_dot (e 0 (by omega)) (e 1 (by omega))) (commute_dot (e 0 (by omega)) (e 2 (by omega))) k2
  rw [kd'] at k3
  obtain ⟨v, hv0, hX', h2C⟩ := sign_vec h3 (hs 4) (hs 5) (hc 4 3 (by decide)) (hc 5 3 (by decide)) (hc 5 4 (by decide)) h10
    (d1 4 _ (cu 4 _ c4)) (d1 5 _ (cu 5 _ c5)) k3 hα' hα0' hg'
  have g : ∀ L, 2 < L → ∀ a, Commute (triple (A 0) (A 1) (A 2)) (A L a) := fun L hL a =>
    (commute_triple h0 (hc 1 0 (by decide)) (hc 2 0 (by decide)) (hc 2 1 (by decide))
      (commute_dot (fun j => hc L 0 (by omega) a j) (fun j => hc L 1 (by omega) a j))
      (commute_dot (fun j => hc L 0 (by omega) a j) (fun j => hc L 2 (by omega) a j))).symm
  have tc : ∀ a {L M : ℕ}, L < 7 → M < 7 → L ≠ M → Commute (∑ M ∈ range 7, A M a) (dot (A L) (A M)) := by
    intro a L M hL hM h
    rw [← add_sum_erase _ (fun M => A M a) (mem_range.2 hL), ← add_sum_erase _ (fun M => A M a) (mem_erase.2 ⟨h.symm, mem_range.2 hM⟩), ← add_assoc]
    refine (rot_dot (hs L) (hs M) (hc M L h.symm) a).add_left (Commute.sum_left _ _ _ fun O hO => ?_)
    obtain ⟨h1, h2⟩ := mem_erase.1 hO
    exact commute_dot (fun j => hc O L (mem_erase.1 h2).1 a j) (fun j => hc O M h1 a j)
  refine ⟨v, hv0, fun a => ?_, ?_, hX'⟩
  · have h3 := h1C (∑ M ∈ range 7, A M a) 0 (tc a (by omega) (by omega) (by decide)) (tc a (by omega) (by omega) (by decide))
      (by rw [hsum, hu, zero_smul])
    have h4 := h2C (∑ M ∈ range 7, A M a) 0 (tc a (by omega) (by omega) (by decide)) (tc a (by omega) (by omega) (by decide)) h3
    rw [h4, zero_smul]
  · exact h2C _ α (commute_dot (g 3 (by omega)) (g 4 (by omega))) (commute_dot (g 3 (by omega)) (g 5 (by omega))) hX
end seven

end QGVol
#print axioms QGVol.reduce7
#print axioms QGVol.exists_eig7
