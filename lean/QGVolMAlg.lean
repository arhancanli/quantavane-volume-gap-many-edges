import QGVolStart

/-! # Joint eigenvectors of `S·(P×Q)` and `S'·(P'×Q')` with chosen signs on vectors of total spin zero

`singlet` builds a vector of total spin zero from a vector of highest weight for two commuting angular momenta of spin `3/2`;
`sign_vec` finds an eigenvector of `S·(P×Q)` to either sign of the area of the triangle; `exists_eig` puts them together. -/

namespace QGVol
open Complex Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `J_+` -/
noncomputable def pl (A : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ := A 0 + I • A 1
/-- `J_-` -/
noncomputable def mi (A : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ := A 0 - I • A 1

section
variable {A : Fin 3 → Matrix ι ι ℂ} (hA : Su2 A)
include hA

theorem pl_mi : pl A * mi A = mi A * pl A + (2 : ℂ) • A 2 := by
  have h3 : pl A * mi A - mi A * pl A = (-2 * I) • (A 0 * A 1 - A 1 * A 0) := by
    simp only [pl, mi, add_mul, mul_sub, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module
  rw [hA.h01, smul_smul, show -2 * I * I = 2 by linear_combination (-2) * I_sq] at h3
  rw [← h3]; abel

theorem hz_mi : A 2 * mi A = mi A * A 2 - mi A := by
  have h3 : A 2 * mi A - mi A * A 2 = (A 2 * A 0 - A 0 * A 2) + I • (A 1 * A 2 - A 2 * A 1) := by
    simp only [mi, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
  rw [hA.h20, hA.h12, smul_smul, I_mul_I] at h3
  have h4 : I • A 1 + (-1 : ℂ) • A 0 = -mi A := by unfold mi; module
  rw [h4] at h3
  rw [sub_eq_iff_eq_add.1 h3]; abel

theorem cas_eq : dot A A = mi A * pl A + (A 2 * A 2 + A 2) := by
  have h : mi A * pl A = A 0 * A 0 + A 1 * A 1 + I • (A 0 * A 1 - A 1 * A 0) := by
    simp only [mi, pl, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, smul_add, smul_sub]; module
  rw [h, hA.h01, smul_smul, I_mul_I]; unfold dot; module
end

/-- the state of total spin zero in the product of two spins `3/2` -/
theorem singlet {K K' : Fin 3 → Matrix ι ι ℂ} (hK : Su2 K) (hK' : Su2 K') (hc : ∀ i j, K' i * K j = K j * K' i)
    {w : ι → ℂ} (hw : w ≠ 0) (e1 : pl K *ᵥ w = 0) (z1 : K 2 *ᵥ w = (3 / 2 : ℂ) • w)
    (e2 : pl K' *ᵥ w = 0) (z2 : K' 2 *ᵥ w = (3 / 2 : ℂ) • w) (hh : ∀ a, (K a + K' a)ᴴ = K a + K' a) :
    ∃ u : ι → ℂ, u ≠ 0 ∧ (∀ a, (K a + K' a) *ᵥ u = 0) ∧
      ∀ (C : Matrix ι ι ℂ) (c : ℂ), (∀ a, Commute C (K a)) → (∀ a, Commute C (K' a)) → C *ᵥ w = c • w → C *ᵥ u = c • u := by
  have EF : ∀ x, pl K *ᵥ (mi K *ᵥ x) = mi K *ᵥ (pl K *ᵥ x) + (2 : ℂ) • (K 2 *ᵥ x) := fun x => by
    rw [mulVec_mulVec, pl_mi hK, add_mulVec, smul_mulVec, mulVec_mulVec]
  have ZF : ∀ x, K 2 *ᵥ (mi K *ᵥ x) = mi K *ᵥ (K 2 *ᵥ x) - mi K *ᵥ x := fun x => by
    rw [mulVec_mulVec, hz_mi hK, sub_mulVec, mulVec_mulVec]
  have EG' : ∀ x, pl K' *ᵥ (mi K' *ᵥ x) = mi K' *ᵥ (pl K' *ᵥ x) + (2 : ℂ) • (K' 2 *ᵥ x) := fun x => by
    rw [mulVec_mulVec, pl_mi hK', add_mulVec, smul_mulVec, mulVec_mulVec]
  have ZG' : ∀ x, K' 2 *ᵥ (mi K' *ᵥ x) = mi K' *ᵥ (K' 2 *ᵥ x) - mi K' *ᵥ x := fun x => by
    rw [mulVec_mulVec, hz_mi hK', sub_mulVec, mulVec_mulVec]
  have EG : ∀ x, pl K *ᵥ (mi K' *ᵥ x) = mi K' *ᵥ (pl K *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec]; congr 1
    simp only [pl, mi, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc]; module
  have ZG : ∀ x, K 2 *ᵥ (mi K' *ᵥ x) = mi K' *ᵥ (K 2 *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec]; congr 1
    simp only [mi, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc]
  have EF' : ∀ x, pl K' *ᵥ (mi K *ᵥ x) = mi K *ᵥ (pl K' *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec]; congr 1
    simp only [pl, mi, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc]; module
  have ZF' : ∀ x, K' 2 *ᵥ (mi K *ᵥ x) = mi K *ᵥ (K' 2 *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec]; congr 1
    simp only [mi, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc]
  have GF : ∀ x, mi K' *ᵥ (mi K *ᵥ x) = mi K *ᵥ (mi K' *ᵥ x) := fun x => by
    rw [mulVec_mulVec, mulVec_mulVec]; congr 1
    simp only [mi, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hc]; module
  refine ⟨mi K' *ᵥ (mi K' *ᵥ (mi K' *ᵥ w)) - mi K *ᵥ (mi K' *ᵥ (mi K' *ᵥ w)) + mi K *ᵥ (mi K *ᵥ (mi K' *ᵥ w))
    - mi K *ᵥ (mi K *ᵥ (mi K *ᵥ w)), ?_, ?_, ?_⟩
  · intro h
    have h36 := congrArg (fun x => pl K' *ᵥ (pl K' *ᵥ (pl K' *ᵥ x))) h
    simp only [mulVec_add, mulVec_sub, mulVec_smul, EF', EG', ZF', ZG', e2, z2, mulVec_zero, smul_zero, zero_add, sub_zero] at h36
    have : (36 : ℂ) • w = 0 := by rw [← h36]; module
    exact hw ((smul_eq_zero.1 this).resolve_left (by norm_num))
  · intro a
    refine kill_all (A := fun a => K a + K' a) (hK.add hK' hc) hh ?_ ?_ a
    · change (K 2 + K' 2) *ᵥ _ = 0
      simp only [add_mulVec, mulVec_add, mulVec_sub, mulVec_smul, ZF, ZG, ZF', ZG', z1, z2]
      module
    · have e : (K 0 + K' 0) + I • (K 1 + K' 1) = pl K + pl K' := by unfold pl; module
      change ((K 0 + K' 0) + I • (K 1 + K' 1)) *ᵥ _ = 0
      rw [e]
      simp only [add_mulVec, mulVec_add, mulVec_sub, mulVec_smul, EF, EG, EF', EG', ZF, ZG, ZF', ZG', z1, z2, e1, e2, mulVec_zero,
        smul_zero, zero_add]
      module
  · intro C c h1 h2 h3
    have CF : ∀ x, C *ᵥ (mi K *ᵥ x) = mi K *ᵥ (C *ᵥ x) := fun x => by
      rw [mulVec_mulVec, mulVec_mulVec]; congr 1
      simp only [mi, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, (h1 _).eq]
    have CG : ∀ x, C *ᵥ (mi K' *ᵥ x) = mi K' *ᵥ (C *ᵥ x) := fun x => by
      rw [mulVec_mulVec, mulVec_mulVec]; congr 1
      simp only [mi, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, (h2 _).eq]
    simp only [mulVec_add, mulVec_sub, mulVec_smul, CF, CG, h3]
    module

/-- both signs of the area of the triangle are eigenvalues of `S·(P×Q)`; every operator that commutes with `S·P` and `S·Q` keeps
its eigenvalue on the new vector -/
theorem sign_vec {S P Q : Fin 3 → Matrix ι ι ℂ} (hS : Half S) (hP : Su2 P) (hQ : Su2 Q)
    (hPS : ∀ i j, P i * S j = S j * P i) (hQS : ∀ i j, Q i * S j = S j * Q i) (hQP : ∀ i j, Q i * P j = P j * Q i)
    {p q r α : ℂ} {v : ι → ℂ} (hv : v ≠ 0) (h1 : dot P P *ᵥ v = (p ^ 2 - 1 / 4) • v) (h2 : dot Q Q *ᵥ v = (q ^ 2 - 1 / 4) • v)
    (h3 : dot (fun i => S i + (P i + Q i)) (fun i => S i + (P i + Q i)) *ᵥ v = (r ^ 2 - 1 / 4) • v)
    (hα : α ^ 2 = ((p + q) ^ 2 - r ^ 2) * (r ^ 2 - (p - q) ^ 2) / 16) (hα0 : α ≠ 0) (hg : 2 * p ^ 2 + 2 * q ^ 2 - r ^ 2 ≠ 0) :
    ∃ v' : ι → ℂ, v' ≠ 0 ∧ triple S P Q *ᵥ v' = α • v' ∧
      ∀ (C : Matrix ι ι ℂ) (c : ℂ), Commute C (dot S P) → Commute C (dot S Q) → C *ᵥ v = c • v → C *ᵥ v' = c • v' := by
  have hX := triangle hS hP hQ hPS hQS hQP h1 h2 h3
  rw [← hα] at hX
  by_cases h : triple S P Q *ᵥ v + α • v = 0
  · have hXv : triple S P Q *ᵥ v = (-α) • v := by rw [eq_neg_of_add_eq_zero_left h, neg_smul]
    set a := qt S P with ha
    set b := qt S Q with hb
    have c1 : a * a * b = b * (a * a) := qt_c1 hS hP hPS hQP
    have c2 : b * b * a = a * (b * b) := qt_c2 hS hQ hQS hQP
    have e1 : (a * a) *ᵥ v = (p ^ 2 / 4) • v := by
      rw [ha, qt_sq hS hP hPS, add_mulVec, smul_mulVec, smul_mulVec, h1, one_mulVec]; module
    have e2 : (b * b) *ᵥ v = (q ^ 2 / 4) • v := by
      rw [hb, qt_sq hS hQ hQS, add_mulVec, smul_mulVec, smul_mulVec, h2, one_mulVec]; module
    have e3 : ((a + b) * (a + b)) *ᵥ v = (r ^ 2 / 4) • v := by
      rw [ha, hb, qt_add_sq hS hP hQ hPS hQS hQP, add_mulVec, smul_mulVec, smul_mulVec, h3, one_mulVec]; module
    have e4 : (a - b) *ᵥ ((a - b) *ᵥ v) = ((2 * p ^ 2 + 2 * q ^ 2 - r ^ 2) / 4) • v := by
      have : (a - b) * (a - b) = a * a + a * a + b * b + b * b - (a + b) * (a + b) := by noncomm_ring
      rw [mulVec_mulVec, this, sub_mulVec, add_mulVec, add_mulVec, add_mulVec, e1, e2, e3]; module
    have anti : (a * b - b * a) * (a - b) = -((a - b) * (a * b - b * a)) := by
      have : (a * b - b * a) * (a - b) + (a - b) * (a * b - b * a) = (a * a * b - b * (a * a)) + (b * b * a - a * (b * b)) := by
        noncomm_ring
      rw [c1, c2, sub_self, sub_self, add_zero] at this
      exact eq_neg_of_add_eq_zero_left this
    refine ⟨(a - b) *ᵥ v, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at e4
      rcases smul_eq_zero.1 e4.symm with h5 | h5
      · exact hg (by linear_combination 4 * h5)
      · exact hv h5
    · have : triple S P Q * (a - b) = -((a - b) * triple S P Q) := by
        rw [triple_eq hS hPS hQS hQP, smul_mul_assoc, mul_smul_comm, anti, smul_neg]
      rw [mulVec_mulVec, this, neg_mulVec, ← mulVec_mulVec, hXv, mulVec_smul]; module
    · intro C c hC1 hC2 hC
      have k1 : Commute C a := hC1.add_right ((Commute.one_right C).smul_right _)
      have k2 : Commute C b := hC2.add_right ((Commute.one_right C).smul_right _)
      rw [mulVec_mulVec, (k1.sub_right k2).eq, ← mulVec_mulVec, hC, mulVec_smul]
  · refine ⟨_, h, ?_, ?_⟩
    · rw [mulVec_add, hX, mulVec_smul]; module
    · intro C c hC1 hC2 hC
      rw [mulVec_add, mulVec_mulVec, (commute_triple hS hPS hQS hQP hC1 hC2).eq, ← mulVec_mulVec, hC, mulVec_smul, mulVec_smul, hC]
      module

section six
variable {A : Fin 6 → Fin 3 → Matrix ι ι ℂ} (hs : ∀ K, Su2 (A K)) (hc : ∀ K L, K ≠ L → ∀ i j, A K i * A L j = A L j * A K i)
include hs hc

theorem cas_comm (K L : Fin 6) (a : Fin 3) : Commute (dot (A K) (A K)) (A L a) := by
  by_cases h : K = L
  · subst h; exact (hs K).casimir a
  · exact (commute_dot (fun j => hc L K (Ne.symm h) a j) (fun j => hc L K (Ne.symm h) a j)).symm

theorem tot_comm (a : Fin 3) {K L : Fin 6} (h : K ≠ L) : Commute (∑ M, A M a) (dot (A K) (A L)) := by
  have e : ∑ M, A M a = (A K a + A L a) + ∑ M ∈ (univ.erase K).erase L, A M a := by
    rw [add_assoc, add_sum_erase _ (fun M => A M a) (mem_erase.2 ⟨h.symm, mem_univ _⟩), add_sum_erase _ (fun M => A M a) (mem_univ _)]
  rw [e]
  refine (rot_dot (hs K) (hs L) (hc L K h.symm) a).add_left (Commute.sum_left _ _ _ fun M hM => ?_)
  obtain ⟨h1, h2⟩ := mem_erase.1 hM
  exact commute_dot (fun j => hc M K (mem_erase.1 h2).1 a j) (fun j => hc M L h1 a j)

/-- two triples `0,1,5` and `2,3,4` with `S_0`, `S_2` of spin one half, both coupled to spin `3/2`: `S_0·(J_1×J_5)` and
`S_2·(J_3×J_4)` have on vectors of total spin zero a common eigenvector to every choice of the two signs -/
theorem exists_eig (hh : ∀ K a, (A K a)ᴴ = A K a) (h0 : Half (A 0)) (h2 : Half (A 2)) {p q p' q' α α' : ℂ} {w : ι → ℂ} (hw : w ≠ 0)
    (c1 : dot (A 1) (A 1) *ᵥ w = (p ^ 2 - 1 / 4) • w) (c5 : dot (A 5) (A 5) *ᵥ w = (q ^ 2 - 1 / 4) • w)
    (c3 : dot (A 3) (A 3) *ᵥ w = (p' ^ 2 - 1 / 4) • w) (c4 : dot (A 4) (A 4) *ᵥ w = (q' ^ 2 - 1 / 4) • w)
    (e1 : pl (fun a => A 0 a + (A 1 a + A 5 a)) *ᵥ w = 0) (z1 : (A 0 2 + (A 1 2 + A 5 2)) *ᵥ w = (3 / 2 : ℂ) • w)
    (e2 : pl (fun a => A 2 a + (A 3 a + A 4 a)) *ᵥ w = 0) (z2 : (A 2 2 + (A 3 2 + A 4 2)) *ᵥ w = (3 / 2 : ℂ) • w)
    (hα : α ^ 2 = ((p + q) ^ 2 - 2 ^ 2) * (2 ^ 2 - (p - q) ^ 2) / 16) (hα0 : α ≠ 0) (hg : 2 * p ^ 2 + 2 * q ^ 2 - 2 ^ 2 ≠ 0)
    (hα' : α' ^ 2 = ((p' + q') ^ 2 - 2 ^ 2) * (2 ^ 2 - (p' - q') ^ 2) / 16) (hα0' : α' ≠ 0)
    (hg' : 2 * p' ^ 2 + 2 * q' ^ 2 - 2 ^ 2 ≠ 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ (∀ a, (∑ K, A K a) *ᵥ v = 0) ∧ triple (A 0) (A 1) (A 5) *ᵥ v = α • v ∧
      triple (A 2) (A 3) (A 4) *ᵥ v = α' • v := by
  have hK : Su2 (fun a => A 0 a + (A 1 a + A 5 a)) :=
    (hs 0).add ((hs 1).add (hs 5) (hc 5 1 (by decide))) fun i j => by
      rw [add_mul, mul_add, hc 1 0 (by decide), hc 5 0 (by decide)]
  have hK' : Su2 (fun a => A 2 a + (A 3 a + A 4 a)) :=
    (hs 2).add ((hs 3).add (hs 4) (hc 4 3 (by decide))) fun i j => by
      rw [add_mul, mul_add, hc 3 2 (by decide), hc 4 2 (by decide)]
  have hKA : ∀ L : Fin 6, (L = 0 ∨ L = 1 ∨ L = 5) → ∀ i j, Commute (A 2 i + (A 3 i + A 4 i)) (A L j) := by
    rintro L (rfl | rfl | rfl) i j <;>
      exact Commute.add_left (hc _ _ (by decide) i j) (Commute.add_left (hc _ _ (by decide) i j) (hc _ _ (by decide) i j))
  have hKK : ∀ i j, (A 2 i + (A 3 i + A 4 i)) * (A 0 j + (A 1 j + A 5 j)) = (A 0 j + (A 1 j + A 5 j)) * (A 2 i + (A 3 i + A 4 i)) :=
    fun i j => ((hKA 0 (by decide) i j).add_right ((hKA 1 (by decide) i j).add_right (hKA 5 (by decide) i j))).eq
  have hsum : ∀ a, ∑ K, A K a = (A 0 a + (A 1 a + A 5 a)) + (A 2 a + (A 3 a + A 4 a)) := fun a => by
    rw [Fin.sum_univ_six]; abel
  obtain ⟨u, hu0, hu, hC⟩ := singlet hK hK' hKK hw e1 z1 e2 z2 (fun a => by simp only [conjTranspose_add, hh])
  have q1 : dot (fun a => A 0 a + (A 1 a + A 5 a)) (fun a => A 0 a + (A 1 a + A 5 a)) *ᵥ w = ((2 : ℂ) ^ 2 - 1 / 4) • w := by
    rw [cas_eq hK, add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, z1, mulVec_smul, z1, mulVec_zero]; module
  have q2 : dot (fun a => A 2 a + (A 3 a + A 4 a)) (fun a => A 2 a + (A 3 a + A 4 a)) *ᵥ w = ((2 : ℂ) ^ 2 - 1 / 4) • w := by
    rw [cas_eq hK', add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, z2, mulVec_smul, z2, mulVec_zero]; module
  have cu : ∀ (K : Fin 6) (c : ℂ), dot (A K) (A K) *ᵥ w = c • w → dot (A K) (A K) *ᵥ u = c • u := fun K c h =>
    hC _ c (fun a => (cas_comm hs hc K 0 a).add_right ((cas_comm hs hc K 1 a).add_right (cas_comm hs hc K 5 a)))
      (fun a => (cas_comm hs hc K 2 a).add_right ((cas_comm hs hc K 3 a).add_right (cas_comm hs hc K 4 a))) h
  have k1 := hC _ _ (fun a => hK.casimir a) (fun a => (commute_dot (fun j => hKK a j) (fun j => hKK a j)).symm) q1
  have k2 := hC _ _ (fun a => commute_dot (fun j => (hKK j a).symm) (fun j => (hKK j a).symm) |>.symm) (fun a => hK'.casimir a) q2
  obtain ⟨v1, h10, hX, h1C⟩ := sign_vec h0 (hs 1) (hs 5) (hc 1 0 (by decide)) (hc 5 0 (by decide)) (hc 5 1 (by decide)) hu0
    (cu 1 _ c1) (cu 5 _ c5) k1 hα hα0 hg
  have d1 : ∀ (K : Fin 6) (c : ℂ), dot (A K) (A K) *ᵥ u = c • u → dot (A K) (A K) *ᵥ v1 = c • v1 := fun K c h =>
    h1C _ c (commute_dot (cas_comm hs hc K 0) (cas_comm hs hc K 1)) (commute_dot (cas_comm hs hc K 0) (cas_comm hs hc K 5)) h
  have e : ∀ L : Fin 6, (L = 0 ∨ L = 1 ∨ L = 5) → ∀ a,
      Commute (dot (fun a => A 2 a + (A 3 a + A 4 a)) (fun a => A 2 a + (A 3 a + A 4 a))) (A L a) := fun L hL a =>
    (commute_dot (fun j => (hKA L hL j a).symm) (fun j => (hKA L hL j a).symm)).symm
  have k3 := h1C _ _ (commute_dot (e 0 (by decide)) (e 1 (by decide))) (commute_dot (e 0 (by decide)) (e 5 (by decide))) k2
  obtain ⟨v, hv0, hX', h2C⟩ := sign_vec h2 (hs 3) (hs 4) (hc 3 2 (by decide)) (hc 4 2 (by decide)) (hc 4 3 (by decide)) h10
    (d1 3 _ (cu 3 _ c3)) (d1 4 _ (cu 4 _ c4)) k3 hα' hα0' hg'
  have g : ∀ L : Fin 6, (L = 2 ∨ L = 3 ∨ L = 4) → ∀ a, Commute (triple (A 0) (A 1) (A 5)) (A L a) := by
    intro L hL a
    refine (commute_triple h0 (hc 1 0 (by decide)) (hc 5 0 (by decide)) (hc 5 1 (by decide)) ?_ ?_).symm <;>
      refine commute_dot (fun j => hc _ _ ?_ a j) (fun j => hc _ _ ?_ a j) <;> rcases hL with rfl | rfl | rfl <;> decide
  refine ⟨v, hv0, fun a => ?_, ?_, hX'⟩
  · have h3 := h1C (∑ K, A K a) 0 (tot_comm hs hc a (by decide)) (tot_comm hs hc a (by decide)) (by rw [hsum, hu, zero_smul])
    have h4 := h2C (∑ K, A K a) 0 (tot_comm hs hc a (by decide)) (tot_comm hs hc a (by decide)) h3
    rw [h4, zero_smul]
  · exact h2C _ α (commute_dot (g 2 (by decide)) (g 3 (by decide))) (commute_dot (g 2 (by decide)) (g 4 (by decide))) hX
end six

end QGVol
#print axioms QGVol.exists_eig
