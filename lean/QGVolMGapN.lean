import QGVolMPath
import QGVolMFinal

/-! # For every number of edges a vertex with a gap

`gap_block`: the bound for four edges when the fourth "edge" is a block of edges, whose total spin is not fixed. The matrices are
restricted to an eigenspace of the square of the angular momentum of the block. -/

namespace QGVol
open Complex Matrix Finset

universe u
section compress
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

theorem commute_triple' {x : Matrix ι ι ℂ} {P Q R : Fin 3 → Matrix ι ι ℂ} (h1 : ∀ i, Commute x (P i)) (h2 : ∀ i, Commute x (Q i))
    (h3 : ∀ i, Commute x (R i)) : Commute x (triple P Q R) :=
  (((h1 0).mul_right (((h2 1).mul_right (h3 2)).sub_right ((h2 2).mul_right (h3 1)))).add_right
    ((h1 1).mul_right (((h2 2).mul_right (h3 0)).sub_right ((h2 0).mul_right (h3 2))))).add_right
    ((h1 2).mul_right (((h2 0).mul_right (h3 1)).sub_right ((h2 1).mul_right (h3 0))))

/-- an isometry `W` onto the eigenspace of a Hermitian matrix `A` to the eigenvalue `μ` -/
theorem eig_iso {A : Matrix ι ι ℂ} (hA : Aᴴ = A) (μ : ℝ) : ∃ (κ : Type u) (_ : Fintype κ) (_ : DecidableEq κ) (W : Matrix ι κ ℂ),
    Wᴴ * W = 1 ∧ A * W = (μ : ℂ) • W ∧ ∀ y : ι → ℂ, A *ᵥ y = (μ : ℂ) • y → W *ᵥ (Wᴴ *ᵥ y) = y := by
  classical
  have hA' : A.IsHermitian := hA
  obtain ⟨U, hU⟩ : ∃ U : Matrix ι ι ℂ, U = (hA'.eigenvectorUnitary : Matrix ι ι ℂ) := ⟨_, rfl⟩
  have U1 : Uᴴ * U = 1 := by rw [hU]; exact Unitary.coe_star_mul_self _
  have U2 : U * Uᴴ = 1 := by rw [hU]; exact Unitary.coe_mul_star_self _
  have AU : ∀ j, A *ᵥ (fun i => U i j) = ((hA'.eigenvalues j : ℝ) : ℂ) • (fun i => U i j) := fun j => by
    have h := hA'.mulVec_eigenvectorBasis j
    have e : (fun i => U i j) = ⇑(hA'.eigenvectorBasis j) := by funext i; rw [hU]; rfl
    rw [e, h]; funext i; simp
  refine ⟨{j // hA'.eigenvalues j = μ}, inferInstance, inferInstance, fun i j => U i j.1, ?_, ?_, ?_⟩
  · ext j k
    have h := congrFun (congrFun U1 j.1) k.1
    refine h.trans ?_
    by_cases hjk : j = k
    · subst hjk; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hjk, Matrix.one_apply_ne (fun h' => hjk (Subtype.ext h'))]
  · ext i j
    have h := congrFun (AU j.1) i
    rw [j.2] at h
    exact h
  · intro y hy
    have h0 : ∀ j, hA'.eigenvalues j ≠ μ → (Uᴴ *ᵥ y) j = 0 := fun j hj => ip_orth hA (AU j) hy hj
    have h1 : U *ᵥ (Uᴴ *ᵥ y) = y := by rw [mulVec_mulVec, U2, one_mulVec]
    funext i
    refine Eq.trans ?_ (congrFun h1 i)
    change ∑ k : {j // hA'.eigenvalues j = μ}, U i k.1 * (Uᴴ *ᵥ y) k.1 = ∑ j, U i j * (Uᴴ *ᵥ y) j
    rw [← Finset.sum_subtype (univ.filter fun j => hA'.eigenvalues j = μ) (fun j => by simp) (fun j => U i j * (Uᴴ *ᵥ y) j), sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · rw [h0 j hj, mul_zero]

/-- **gap for three edges and a block**: `P, Q, R` have fixed spins, `D` is any angular momentum -/
theorem gap_block {P Q R D : Fin 3 → Matrix ι ι ℂ} {p q r : ℝ} (hP : Su2 P) (hQ : Su2 Q) (hR : Su2 R) (hD : Su2 D)
    (QP : ∀ i j, Q i * P j = P j * Q i) (RP : ∀ i j, R i * P j = P j * R i) (DP : ∀ i j, D i * P j = P j * D i)
    (RQ : ∀ i j, R i * Q j = Q j * R i) (DQ : ∀ i j, D i * Q j = Q j * D i) (DR : ∀ i j, D i * R j = R j * D i)
    (cP : dot P P = ((p : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)) (cQ : dot Q Q = ((q : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ))
    (cR : dot R R = ((r : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)) (sP : ∀ a, (P a)ᴴ = P a) (sQ : ∀ a, (Q a)ᴴ = Q a) (sR : ∀ a, (R a)ᴴ = R a)
    (sD : ∀ a, (D a)ᴴ = D a) (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) (hr : 1 / 2 ≤ r) {v : ι → ℂ} (hv0 : v ≠ 0)
    (hv : ∀ i, (P i + Q i + R i + D i) *ᵥ v = 0) {lam : ℝ} (hlam : lam ≠ 0) (hT : triple P Q R *ᵥ v = (lam : ℂ) • v) :
    1 / (16 * √2) ≤ |lam| := by
  have sA : (dot D D)ᴴ = dot D D := by simp only [dot, conjTranspose_add, conjTranspose_mul, sD]
  have aP : ∀ i, Commute (dot D D) (P i) := fun i => (commute_dot (fun j => (DP j i).symm) (fun j => (DP j i).symm)).symm
  have aQ : ∀ i, Commute (dot D D) (Q i) := fun i => (commute_dot (fun j => (DQ j i).symm) (fun j => (DQ j i).symm)).symm
  have aR : ∀ i, Commute (dot D D) (R i) := fun i => (commute_dot (fun j => (DR j i).symm) (fun j => (DR j i).symm)).symm
  have aD : ∀ i, Commute (dot D D) (D i) := fun i => hD.casimir i
  have aT := commute_triple' aP aQ aR
  obtain ⟨μ, hμ⟩ := Pr_exists sA hv0
  obtain ⟨w, hw⟩ : ∃ w, w = Pr (dot D D) μ *ᵥ v := ⟨_, rfl⟩
  rw [← hw] at hμ
  have wA : dot D D *ᵥ w = (μ : ℂ) • w := by rw [hw]; exact A_Pr sA μ v
  have wv : ∀ i, (P i + Q i + R i + D i) *ᵥ w = 0 := fun i => by
    rw [hw, mulVec_mulVec, ← (Pr_comm sA ((((aP i).add_right (aQ i)).add_right (aR i)).add_right (aD i)) μ).eq, ← mulVec_mulVec, hv i, mulVec_zero]
  have wT : triple P Q R *ᵥ w = (lam : ℂ) • w := by
    rw [hw, mulVec_mulVec, ← (Pr_comm sA aT μ).eq, ← mulVec_mulVec, hT, mulVec_smul]
  have hμ0 : 0 ≤ μ := by
    have h1 : ∀ i, ip w ((D i * D i) *ᵥ w) = (nsq (D i *ᵥ w) : ℂ) := fun i => by rw [← mulVec_mulVec, ip_mv (sD i), ip_self]
    have h2 : ip w (dot D D *ᵥ w) = ((nsq (D 0 *ᵥ w) + nsq (D 1 *ᵥ w) + nsq (D 2 *ᵥ w) : ℝ) : ℂ) := by
      simp only [dot, add_mulVec, ip_add, h1]; push_cast; ring
    rw [wA, ip_smul, ip_self] at h2
    have h3 : μ * nsq w = nsq (D 0 *ᵥ w) + nsq (D 1 *ᵥ w) + nsq (D 2 *ᵥ w) := by exact_mod_cast h2
    have h4 : 0 ≤ μ * nsq w := by rw [h3]; exact add_nonneg (add_nonneg (nsq_nonneg _) (nsq_nonneg _)) (nsq_nonneg _)
    exact nonneg_of_mul_nonneg_left h4 (nsq_pos hμ)
  obtain ⟨κ, i1, i2, W, W1, W2, W3⟩ := eig_iso sA μ
  -- restriction to the eigenspace is multiplicative on matrices that commute with `D²`
  have W4 : ∀ X, Commute (dot D D) X → X * W = W * (Wᴴ * X * W) := by
    intro X hX
    ext i k
    have h1 : dot D D *ᵥ (fun i => (X * W) i k) = (μ : ℂ) • (fun i => (X * W) i k) := by
      have : dot D D * (X * W) = (μ : ℂ) • (X * W) := by rw [← Matrix.mul_assoc, hX.eq, Matrix.mul_assoc, W2, Matrix.mul_smul]
      funext j; exact congrFun (congrFun this j) k
    have h2 := congrFun (W3 _ h1) i
    rw [Matrix.mul_assoc]
    exact h2.symm
  let φ : Matrix ι ι ℂ → Matrix κ κ ℂ := fun X => Wᴴ * X * W
  have φm : ∀ X Y, Commute (dot D D) Y → φ (X * Y) = φ X * φ Y := fun X Y hY => by
    change Wᴴ * (X * Y) * W = Wᴴ * X * W * (Wᴴ * Y * W)
    rw [Matrix.mul_assoc (Wᴴ * X) W, ← W4 Y hY]; simp only [Matrix.mul_assoc]
  have φa : ∀ X Y, φ (X + Y) = φ X + φ Y := fun X Y => by change Wᴴ * (X + Y) * W = _; rw [Matrix.mul_add, Matrix.add_mul]
  have φs : ∀ X Y, φ (X - Y) = φ X - φ Y := fun X Y => by change Wᴴ * (X - Y) * W = _; rw [Matrix.mul_sub, Matrix.sub_mul]
  have φc : ∀ (c : ℂ) X, φ (c • X) = c • φ X := fun c X => by change Wᴴ * (c • X) * W = _; rw [Matrix.mul_smul, Matrix.smul_mul]
  have φ1 : φ 1 = 1 := by change Wᴴ * 1 * W = 1; rw [Matrix.mul_one, W1]
  have φh : ∀ X, Xᴴ = X → (φ X)ᴴ = φ X := fun X hX => by
    change (Wᴴ * X * W)ᴴ = Wᴴ * X * W
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX, Matrix.mul_assoc]
  have φsu : ∀ X : Fin 3 → Matrix ι ι ℂ, Su2 X → (∀ i, Commute (dot D D) (X i)) → Su2 (fun i => φ (X i)) := fun X h hc =>
    ⟨by rw [← φm _ _ (hc 1), ← φm _ _ (hc 0), ← φs, h.h01, φc], by rw [← φm _ _ (hc 2), ← φm _ _ (hc 1), ← φs, h.h12, φc],
      by rw [← φm _ _ (hc 0), ← φm _ _ (hc 2), ← φs, h.h20, φc]⟩
  have φcm : ∀ X Y : Fin 3 → Matrix ι ι ℂ, (∀ i, Commute (dot D D) (X i)) → (∀ i, Commute (dot D D) (Y i)) → (∀ i j, Y i * X j = X j * Y i) →
      ∀ i j, φ (Y i) * φ (X j) = φ (X j) * φ (Y i) := fun X Y hX hY h i j => by rw [← φm _ _ (hX j), ← φm _ _ (hY i), h]
  have φd : ∀ X Y : Fin 3 → Matrix ι ι ℂ, (∀ i, Commute (dot D D) (Y i)) → dot (fun i => φ (X i)) (fun i => φ (Y i)) = φ (dot X Y) :=
    fun X Y hY => by simp only [dot, φa, φm _ _ (hY _)]
  have φt : triple (fun i => φ (P i)) (fun i => φ (Q i)) (fun i => φ (R i)) = φ (triple P Q R) := by
    have c1 : ∀ i j k l, Commute (dot D D) (Q i * R j - Q k * R l) := fun i j k l => ((aQ i).mul_right (aR j)).sub_right ((aQ k).mul_right (aR l))
    simp only [triple, φa, φm _ _ (c1 _ _ _ _), φs, φm _ _ (aR _)]
  have φv : ∀ X, φ X *ᵥ (Wᴴ *ᵥ w) = Wᴴ *ᵥ (X *ᵥ w) := fun X => by
    change (Wᴴ * X * W) *ᵥ (Wᴴ *ᵥ w) = _
    rw [← mulVec_mulVec, W3 w wA, ← mulVec_mulVec]
  have t0 : 0 ≤ μ + 1 / 4 := by linarith
  have ht := Real.sq_sqrt t0
  have ht2 : 1 / 2 ≤ √(μ + 1 / 4) := Real.le_sqrt_of_sq_le (by linarith)
  have quad : Quad (fun i => φ (P i)) (fun i => φ (Q i)) (fun i => φ (R i)) (fun i => φ (D i)) p q r (√(μ + 1 / 4)) :=
    { hP := φsu P hP aP, hQ := φsu Q hQ aQ, hR := φsu R hR aR, hD := φsu D hD aD
      QP := φcm P Q aP aQ QP, RP := φcm P R aP aR RP, DP := φcm P D aP aD DP, RQ := φcm Q R aQ aR RQ, DQ := φcm Q D aQ aD DQ
      DR := φcm R D aR aD DR
      cP := by rw [φd P P aP, cP, φc, φ1]
      cQ := by rw [φd Q Q aQ, cQ, φc, φ1]
      cR := by rw [φd R R aR, cR, φc, φ1]
      cD := by
        rw [φd D D aD]
        change Wᴴ * dot D D * W = _
        rw [Matrix.mul_assoc, W2, Matrix.mul_smul, W1]
        congr 1
        have : ((√(μ + 1 / 4) : ℝ) : ℂ) ^ 2 = ((μ + 1 / 4 : ℝ) : ℂ) := by rw [← ofReal_pow, ht]
        rw [this]; push_cast; ring
      sP := fun i => φh _ (sP i), sQ := fun i => φh _ (sQ i), sR := fun i => φh _ (sR i), sD := fun i => φh _ (sD i) }
  have c0 : Wᴴ *ᵥ w ≠ 0 := fun h => hμ (by rw [← W3 w wA, h, mulVec_zero])
  have cz : Quad.Z0 (fun i => φ (P i)) (fun i => φ (Q i)) (fun i => φ (R i)) (fun i => φ (D i)) (Wᴴ *ᵥ w) := fun i => by
    change (φ (P i) + φ (Q i) + φ (R i) + φ (D i)) *ᵥ (Wᴴ *ᵥ w) = 0
    rw [← φa, ← φa, ← φa, φv, wv i, mulVec_zero]
  have cT : triple (fun i => φ (P i)) (fun i => φ (Q i)) (fun i => φ (R i)) *ᵥ (Wᴴ *ᵥ w) = (lam : ℂ) • (Wᴴ *ᵥ w) := by
    rw [φt, φv, wT, mulVec_smul]
  refine le_trans ?_ (quad.gap hp hq hr ht2 c0 cz hlam cT)
  exact div_le_div_of_nonneg_right (le_min (by linarith) (by linarith)) (by positivity)
end compress

namespace Three
section ring
variable {R : Type*} [Ring R] [Algebra ℂ R]
variable (J : ℕ → Fin 3 → R)
/-- total angular momentum of the edges `3, …, 2 + m` -/
def Pm (m : ℕ) (a : Fin 3) : R := ∑ i ∈ range m, J (3 + i) a
/-- `Σ_{i<j} J_i × J_j` over the edges `3, …, 2 + m` -/
def Wm : ℕ → Fin 3 → R
  | 0 => fun _ => 0
  | m + 1 => fun a => Wm m a + cross (Pm J m) (J (3 + m)) a
/-- `Σ_{i<j<k} (J_i × J_j)·J_k` over the edges `3, …, 2 + m` -/
def Cm : ℕ → R
  | 0 => 0
  | m + 1 => Cm m + dot (Wm J m) (J (3 + m))

variable {J} (hs : ∀ K, Su2 (J K)) (hc : ∀ K L, K ≠ L → ∀ i j, J K i * J L j = J L j * J K i)
include hc

theorem Pm_comm {m L : ℕ} (h : L < 3 ∨ 3 + m ≤ L) (i j : Fin 3) : Pm J m i * J L j = J L j * Pm J m i := by
  unfold Pm
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun k hk => hc _ _ (by have := mem_range.1 hk; omega) i j

include hs
theorem Pm_su2 : ∀ m, Su2 (Pm J m)
  | 0 => by constructor <;> simp [Pm]
  | m + 1 => by
    have h : Pm J (m + 1) = fun a => Pm J m a + J (3 + m) a := by funext a; exact sum_range_succ _ _
    rw [h]
    exact (Pm_su2 m).add (hs _) fun i j => (Pm_comm hc (Or.inr le_rfl) j i).symm

theorem Wm_Pm (m : ℕ) : dot (Wm J m) (Pm J m) = Cm J m := by
  induction m with
  | zero => simp [dot, Wm, Cm]
  | succ m ih =>
    have h : Pm J (m + 1) = fun a => Pm J m a + J (3 + m) a := by funext a; exact sum_range_succ _ _
    have h2 := triple_self (Pm_su2 hs hc m) (hs (3 + m)) (fun i j => (Pm_comm hc (Or.inr le_rfl) j i).symm)
    rw [h, Cm, ← ih, dot_add]
    change dot (fun a => Wm J m a + cross (Pm J m) (J (3 + m)) a) _ + dot (fun a => Wm J m a + cross (Pm J m) (J (3 + m)) a) _ = _
    rw [dot_add₁, dot_add₁, dot_cross, dot_cross]
    linear_combination (norm := abel) h2

variable {e : ℕ → ℕ → ℕ → ℂ} {e' : ℕ → ℕ → ℂ} {M : ℕ} (h1 : ∀ i j k, i < j → j < k → k < M → e (3 + i) (3 + j) (3 + k) = 1)
  (h2 : ∀ q i j, q < 3 → i < j → j < M → e q (3 + i) (3 + j) = 1) (h3 : ∀ q r i, q < r → r < 3 → i < M → e q r (3 + i) = e' q r)
include h1 h2 h3

omit hs in
theorem split2 (b : ℕ) (hb : b < M) : ∀ m, m ≤ b → S2 (3 + m) (fun K L => e K L (3 + b) • triple (J K) (J L) (J (3 + b)))
    = S2 3 (fun q r => e' q r • triple (J q) (J r) (J (3 + b))) + ∑ q ∈ range 3, triple (J q) (Pm J m) (J (3 + b))
      + dot (Wm J m) (J (3 + b)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have : ∀ q, triple (J q) (Pm J 0) (J (3 + b)) = 0 := fun q => by simp [triple, Pm]
    simp only [this, sum_const_zero, add_zero]
    rw [show dot (Wm J 0) (J (3 + b)) = 0 by simp [dot, Wm], add_zero]
    unfold S2
    refine sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
    beta_reduce
    split_ifs with h
    · rw [h3 q r b h (mem_range.1 hr) hb]
    · rfl
  | succ m ih =>
    intro hm
    have g : ∀ q, triple (J q) (Pm J (m + 1)) (J (3 + b)) = triple (J q) (Pm J m) (J (3 + b)) + triple (J q) (J (3 + m)) (J (3 + b)) := by
      intro q
      have h : Pm J (m + 1) = fun a => Pm J m a + J (3 + m) a := by funext a; exact sum_range_succ _ _
      rw [h, triple_add₂]
    have g2 : dot (Wm J (m + 1)) (J (3 + b)) = dot (Wm J m) (J (3 + b)) + triple (Pm J m) (J (3 + m)) (J (3 + b)) := by
      rw [← dot_cross, ← dot_add₁]; rfl
    have g3 : ∑ K ∈ range (3 + m), e K (3 + m) (3 + b) • triple (J K) (J (3 + m)) (J (3 + b))
        = ∑ q ∈ range 3, triple (J q) (J (3 + m)) (J (3 + b)) + triple (Pm J m) (J (3 + m)) (J (3 + b)) := by
      rw [sum_range_add, show triple (Pm J m) (J (3 + m)) (J (3 + b)) = ∑ i ∈ range m, triple (J (3 + i)) (J (3 + m)) (J (3 + b)) from
        triple_sum₁ (range m) _ _ (fun i => J (3 + i))]
      congr 1
      · exact sum_congr rfl fun q hq => by rw [h2 q m b (mem_range.1 hq) (by omega) hb, one_smul]
      · exact sum_congr rfl fun i hi => by rw [h1 i m b (mem_range.1 hi) (by omega) hb, one_smul]
    rw [← add_assoc, S2_succ, ih (by omega), g3, sum_congr rfl fun q _ => g q, sum_add_distrib, g2]
    abel

/-- the operator `Σ e(KLO) J_K·(J_L×J_O)` of `3 + m` edges -/
theorem split3 (m : ℕ) (hm : m ≤ M) : S3 (3 + m) (fun K L O => e K L O • triple (J K) (J L) (J O))
    = S3 3 (fun K L O => e K L O • triple (J K) (J L) (J O)) + S2 3 (fun q r => e' q r • triple (J q) (J r) (Pm J m))
      + dot (Wm J m) (fun a => (∑ q ∈ range 3, J q a) + Pm J m a) := by
  rw [dot_add, Wm_Pm hs hc, ← add_assoc]
  induction m with
  | zero =>
    have : ∀ q r, triple (J q) (J r) (Pm J 0) = 0 := fun q r => by simp [triple, Pm]
    simp [this, S2, Wm, Cm, dot]
  | succ m ih =>
    have h : Pm J (m + 1) = fun a => Pm J m a + J (3 + m) a := by funext a; exact sum_range_succ _ _
    have g1 : S2 3 (fun q r => e' q r • triple (J q) (J r) (Pm J (m + 1)))
        = S2 3 (fun q r => e' q r • triple (J q) (J r) (Pm J m)) + S2 3 (fun q r => e' q r • triple (J q) (J r) (J (3 + m))) := by
      unfold S2
      rw [← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      beta_reduce
      split_ifs
      · rw [h, triple_add, smul_add]
      · rw [add_zero]
    have g2 : dot (Wm J (m + 1)) (fun a => ∑ q ∈ range 3, J q a)
        = dot (Wm J m) (fun a => ∑ q ∈ range 3, J q a) + ∑ q ∈ range 3, triple (J q) (Pm J m) (J (3 + m)) := by
      have : dot (Wm J (m + 1)) (fun a => ∑ q ∈ range 3, J q a)
          = dot (Wm J m) (fun a => ∑ q ∈ range 3, J q a) + dot (cross (Pm J m) (J (3 + m))) (fun a => ∑ q ∈ range 3, J q a) := by
        rw [← dot_add₁]; rfl
      rw [this, dot_sum _ (cross (Pm J m) (J (3 + m)))]
      congr 1
      refine sum_congr rfl fun q hq => ?_
      have hq := mem_range.1 hq
      rw [dot_cross, triple_cyc (fun i j => Pm_comm hc (Or.inl hq) i j) (fun i j => hc _ _ (by omega) i j)]
    rw [← add_assoc, S3_succ, ih (by omega), split2 hc h1 h2 h3 m (by omega) m le_rfl, g1, g2, Cm]
    abel


omit hs hc h1 h2 h3 in
theorem three (J : ℕ → Fin 3 → R) (P : Fin 3 → R) (e : ℕ → ℕ → ℕ → ℂ) (e' : ℕ → ℕ → ℂ) :
    S3 3 (fun K L O => e K L O • triple (J K) (J L) (J O)) + S2 3 (fun q r => e' q r • triple (J q) (J r) P)
    = e 0 1 2 • triple (J 0) (J 1) (J 2) + (e' 0 1 • triple (J 0) (J 1) P + e' 0 2 • triple (J 0) (J 2) P + e' 1 2 • triple (J 1) (J 2) P) := by
  simp (decide := true) only [S3, S2, sum_range_succ, sum_range_zero, if_true, if_false, add_zero, zero_add]
end ring

/-- the tangents `(1,-1,3), (1,1,3), (1,0,1)`, then `(1, -1/(i+4), 1/(i+4)²)`: a point in a triangle, one corner of which is split -/
noncomputable def tgs3 : ℕ → Fin 3 → ℝ
  | 0 => ![1, -1, 3]
  | 1 => ![1, 1, 3]
  | 2 => ![1, 0, 1]
  | i + 3 => ![1, -1 / (i + 4), 1 / (i + 4) ^ 2]

theorem arc (i : ℕ) : ∃ x : ℝ, -(1 / 4) ≤ x ∧ x < 0 ∧ x = -1 / (i + 4) ∧ tgs3 (3 + i) = ![1, x, x ^ 2] := by
  obtain ⟨x, h1, h2, h3, h4⟩ := tgs_arc i
  refine ⟨x, h1, h2, h3, ?_⟩
  rw [← h4, Nat.add_comm 3 i, Nat.add_comm 5 i]; rfl

theorem s1 {i j k : ℕ} (h : i < j) (h' : j < k) : eN tgs3 (3 + i) (3 + j) (3 + k) = 1 := by
  obtain ⟨a, -, -, ea, ha⟩ := arc i
  obtain ⟨b, -, -, eb, hb⟩ := arc j
  obtain ⟨c, -, -, ec, hc⟩ := arc k
  have h1 := arc_lt h
  have h2 := arc_lt h'
  rw [← ea, ← eb] at h1
  rw [← eb, ← ec] at h2
  refine eN_pos ?_
  rw [ha, hb, hc, det1, show (b - a) * (c ^ 2 - a ^ 2) - (b ^ 2 - a ^ 2) * (c - a) = (b - a) * (c - b) * (c - a) by ring]
  exact mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (by linarith)

theorem s2 {q i j : ℕ} (hq : q < 3) (h : i < j) : eN tgs3 q (3 + i) (3 + j) = 1 := by
  obtain ⟨a, a1, a2, ea, ha⟩ := arc i
  obtain ⟨b, b1, b2, eb, hb⟩ := arc j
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

/-- signs `ε(q, r, a)` for `q < r < 3` and `a` on the arc -/
def e3 (q r : ℕ) : ℝ := if q = 1 ∧ r = 2 then 1 else -1

theorem s3 {q r i : ℕ} (hq : q < r) (hr : r < 3) : eN tgs3 q r (3 + i) = e3 q r := by
  obtain ⟨a, a1, a2, ea, ha⟩ := arc i
  have h2 : 0 < a ^ 2 := by nlinarith [mul_pos_of_neg_of_neg a2 a2]
  have h3 : a ^ 2 ≤ 1 / 16 := by nlinarith
  interval_cases r <;> interval_cases q <;>
  first
  | (refine (eN_neg ?_).trans (by simp [e3]); rw [ha]; change Matrix.det (Matrix.of ![![1, _, _], ![1, _, _], ![1, _, _]]) < 0
     rw [det1]; linarith)
  | (refine (eN_pos ?_).trans (by simp [e3]); rw [ha]; change 0 < Matrix.det (Matrix.of ![![1, _, _], ![1, _, _], ![1, _, _]])
     rw [det1]; linarith)

theorem s4 : eN tgs3 0 1 2 = -1 := eN_neg (by norm_num [tgs3, Matrix.det_fin_three])

theorem gp {K L O : ℕ} (h : K < L) (h' : L < O) : Matrix.det (Matrix.of ![tgs3 K, tgs3 L, tgs3 O]) ≠ 0 := by
  have key : eN tgs3 K L O ≠ 0 := by
    by_cases hO : O < 3
    · obtain ⟨rfl, rfl, rfl⟩ : K = 0 ∧ L = 1 ∧ O = 2 := by omega
      rw [s4]; norm_num
    · obtain ⟨o, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hO)
      by_cases hL : L < 3
      · rw [s3 h hL]; unfold e3; split_ifs <;> norm_num
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hL)
        by_cases hK : K < 3
        · rw [s2 hK (by omega)]; norm_num
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hK)
          rw [s1 (by omega) (by omega)]; norm_num
  intro h0
  exact key (by simp [eN, h0])

section vertex
variable {m : ℕ} (d : Fin (3 + m) → ℕ) {v : Idx d → ℂ}

theorem tot (hv : Inv d v) (a : Fin 3) : (Jx d 0 a + Jx d 1 a + Jx d 2 a + Pm (Jx d) m a) *ᵥ v = 0 := by
  have h := hv a
  have e : ∑ K : Fin (3 + m), Jop d K a = Jx d 0 a + Jx d 1 a + Jx d 2 a + Pm (Jx d) m a := by
    have e1 : ∑ K : Fin (3 + m), Jop d K a = ∑ K : Fin (3 + m), Jx d (K : ℕ) a := sum_congr rfl fun K _ => by rw [Jx_fin]
    rw [e1, Fin.sum_univ_eq_sum_range (fun K => Jx d K a) (3 + m), sum_range_add]
    simp only [sum_range_succ, sum_range_zero, zero_add]; rfl
  rwa [e] at h

/-- at the vertex `tgs3` the operator `Q` is `-2 J_0·(J_1×J_2)` on gauge invariant vectors -/
theorem Q_arc (hv : Inv d v) : Qop (fun K : Fin (3 + m) => tgs3 K) d *ᵥ v = (-2 : ℂ) • triple (Jx d 0) (Jx d 1) (Jx d 2) *ᵥ v := by
  have hz := tot d hv
  have hW : dot (Wm (Jx d) m) (fun a => (∑ q ∈ range 3, Jx d q a) + Pm (Jx d) m a) *ᵥ v = 0 := by
    have hz' : ∀ a, ((∑ q ∈ range 3, Jx d q a) + Pm (Jx d) m a) *ᵥ v = 0 := fun a => by
      simpa only [sum_range_succ, sum_range_zero, zero_add] using hz a
    simp only [dot, add_mulVec _ _ v, ← mulVec_mulVec]
    simp only [← add_mulVec, hz', mulVec_zero, add_zero]
  have z0 : ∀ A B : Fin 3 → Matrix (Idx d) (Idx d) ℂ, triple A B (fun _ => 0) = 0 := fun A B => by simp [triple]
  have c10 : ∀ i j, Jx d 1 i * Jx d 0 j = Jx d 0 j * Jx d 1 i := Jx_comm d 1 0 (by decide)
  have c20 : ∀ i j, Jx d 2 i * Jx d 0 j = Jx d 0 j * Jx d 2 i := Jx_comm d 2 0 (by decide)
  have c21 : ∀ i j, Jx d 2 i * Jx d 1 j = Jx d 1 j * Jx d 2 i := Jx_comm d 2 1 (by decide)
  have t01 := elim (Jx_su2 d 0) (Jx_su2 d 1) c10 (R₁ := Jx d 2) (R₂ := fun _ => 0) (D := Pm (Jx d) m) (v := v) (fun a => by have := hz a; simpa only [add_zero] using this)
  have t02 := elim (Jx_su2 d 0) (Jx_su2 d 2) c20 (R₁ := Jx d 1) (R₂ := fun _ => 0) (D := Pm (Jx d) m) (v := v) (fun a => by
    have := hz a
    rw [show Jx d 0 a + Jx d 1 a + Jx d 2 a = Jx d 0 a + Jx d 2 a + Jx d 1 a by abel] at this
    simpa only [add_zero] using this)
  have t12 := elim (Jx_su2 d 1) (Jx_su2 d 2) c21 (R₁ := Jx d 0) (R₂ := fun _ => 0) (D := Pm (Jx d) m) (v := v) (fun a => by
    have := hz a
    rw [show Jx d 0 a + Jx d 1 a + Jx d 2 a = Jx d 1 a + Jx d 2 a + Jx d 0 a by abel] at this
    simpa only [add_zero] using this)
  rw [z0, add_zero] at t01 t02 t12
  rw [triple_swap (A := Jx d 0) (B := Jx d 1) (C := Jx d 2) c21, neg_mulVec] at t02
  rw [triple_cyc (A := Jx d 0) (B := Jx d 1) (C := Jx d 2) c10 c20] at t12
  rw [Qop_range, split3 (Jx_su2 d) (Jx_comm d) (e := fun K L O => ((eN tgs3 K L O : ℝ) : ℂ)) (e' := fun q r => ((e3 q r : ℝ) : ℂ)) (M := m)
    (fun i j k a b _ => by exact_mod_cast s1 a b) (fun q i j a b _ => by exact_mod_cast s2 a b)
    (fun q r i a b _ => by exact_mod_cast s3 a b) m le_rfl, add_mulVec, hW, add_zero, three]
  simp only [add_mulVec, smul_mulVec, t01, t02, t12, s4]
  simp only [show e3 0 1 = -1 by simp [e3], show e3 0 2 = -1 by simp [e3], show e3 1 2 = 1 by simp [e3]]
  push_cast; module

/-- every non-zero eigenvalue of `Q` at the vertex `tgs3`, for all spins, has modulus at least `1/(8 √2)` -/
theorem arc_gap (hv0 : v ≠ 0) (hv : Inv d v) {x : ℝ} (hx : x ≠ 0) (h : Qop (fun K : Fin (3 + m) => tgs3 K) d *ᵥ v = (x : ℂ) • v) :
    1 / (8 * √2) ≤ |x| := by
  rw [Q_arc d hv] at h
  have hT : triple (Jx d 0) (Jx d 1) (Jx d 2) *ᵥ v = ((-x / 2 : ℝ) : ℂ) • v := by
    have e : triple (Jx d 0) (Jx d 1) (Jx d 2) *ᵥ v = (-1 / 2 : ℂ) • ((-2 : ℂ) • triple (Jx d 0) (Jx d 1) (Jx d 2) *ᵥ v) := by module
    rw [e, h]; push_cast; module
  have cas : ∀ K : ℕ, ∀ hK : K < 3 + m, dot (Jx d K) (Jx d K)
      = (((((d ⟨K, hK⟩ : ℝ) + 1) / 2 : ℝ) : ℂ) ^ 2 - 1 / 4) • (1 : Matrix (Idx d) (Idx d) ℂ) := fun K hK => by
    rw [show Jx d K = Jop d ⟨K, hK⟩ from Jx_fin d ⟨K, hK⟩, Jop_cas]; push_cast; rfl
  have her : ∀ (K : ℕ) (a : Fin 3), (Jx d K a)ᴴ = Jx d K a := fun K a => by
    by_cases hK : K < 3 + m
    · rw [show Jx d K = Jop d ⟨K, hK⟩ from Jx_fin d ⟨K, hK⟩]; exact Jop_herm d _ a
    · rw [Jx_out d hK]; simp
  have hl : ∀ n : ℕ, (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / 2 := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have := gap_block (Jx_su2 d 0) (Jx_su2 d 1) (Jx_su2 d 2) (Pm_su2 (Jx_su2 d) (Jx_comm d) m) (Jx_comm d 1 0 (by decide)) (Jx_comm d 2 0 (by decide))
    (Pm_comm (Jx_comm d) (Or.inl (by decide))) (Jx_comm d 2 1 (by decide)) (Pm_comm (Jx_comm d) (Or.inl (by decide)))
    (Pm_comm (Jx_comm d) (Or.inl (by decide))) (cas 0 (by omega)) (cas 1 (by omega)) (cas 2 (by omega)) (her 0) (her 1) (her 2)
    (fun a => by unfold Pm; rw [conjTranspose_sum]; exact sum_congr rfl fun i _ => her _ a) (hl _) (hl _) (hl _) hv0 (tot d hv)
    (div_ne_zero (neg_ne_zero.2 hx) two_ne_zero) hT
  rw [abs_div, abs_neg, abs_two, le_div_iff₀ (by norm_num)] at this
  refine le_trans (le_of_eq ?_) this
  rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]; ring
end vertex
end Three

/-- **For every number `N ≥ 4` of edges there is a vertex in general position with a gap**: over all spins every non-zero eigenvalue of `Q` on
gauge invariant vectors has modulus at least `1/(8 √2)`. (`Three.Q_arc`: there `Q = -2 J_0·(J_1×J_2)`, which is not zero.) -/
theorem gap_every_N (N : ℕ) (hN : 4 ≤ N) :
    ∃ t : Fin N → Fin 3 → ℝ, (∀ K L O : Fin N, K < L → L < O → Matrix.det (Matrix.of ![t K, t L, t O]) ≠ 0) ∧
      ∀ (d : Fin N → ℕ) (v : Idx d → ℂ), v ≠ 0 → Inv d v → ∀ x : ℝ, x ≠ 0 → Qop t d *ᵥ v = (x : ℂ) • v → 1 / (8 * √2) ≤ |x| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ N by omega)
  exact ⟨fun K => Three.tgs3 K, fun K L O h h' => Three.gp h h', fun d v hv0 hv x hx h => Three.arc_gap d hv0 hv hx h⟩

end QGVol
#print axioms QGVol.gap_block
#print axioms QGVol.gap_every_N
