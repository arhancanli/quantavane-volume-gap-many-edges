import QGVolMSq
import QGVolStart

/-! # Matrix elements of `T = J_1·(J_2×J_3)` between the total spins `l-1` and `l` of the pair `1,2`, on vectors of total spin zero

`p, q, r, t` are the four spins plus `1/2`. No basis is used: the formula is the square of the norm of the component of `T v` with pair spin `l-1`. -/

namespace QGVol
open Complex Matrix Finset

section ip
variable {ι : Type*} [Fintype ι]
/-- the inner product -/
def ip (u v : ι → ℂ) : ℂ := star u ⬝ᵥ v
theorem ip_add (u v w : ι → ℂ) : ip u (v + w) = ip u v + ip u w := dotProduct_add _ _ _
theorem ip_sub (u v w : ι → ℂ) : ip u (v - w) = ip u v - ip u w := dotProduct_sub _ _ _
theorem ip_neg (u v : ι → ℂ) : ip u (-v) = -ip u v := dotProduct_neg _ _
theorem ip_smul (c : ℂ) (u v : ι → ℂ) : ip u (c • v) = c * ip u v := by unfold ip; rw [dotProduct_smul, smul_eq_mul]
theorem add_ip (u v w : ι → ℂ) : ip (u + v) w = ip u w + ip v w := by unfold ip; rw [star_add, add_dotProduct]
theorem sub_ip (u v w : ι → ℂ) : ip (u - v) w = ip u w - ip v w := by unfold ip; rw [star_sub, sub_dotProduct]
theorem smul_ip (c : ℂ) (u v : ι → ℂ) : ip (c • u) v = star c * ip u v := by unfold ip; rw [star_smul, smul_dotProduct, smul_eq_mul]
theorem rsmul_ip (c : ℝ) (u v : ι → ℂ) : ip ((c : ℂ) • u) v = c * ip u v := by
  rw [smul_ip, show star (c : ℂ) = c from Complex.conj_ofReal c]
theorem I_ip (u v : ι → ℂ) : ip (I • u) v = -I * ip u v := by rw [smul_ip, show star I = -I from Complex.conj_I]
theorem ip_mv {A : Matrix ι ι ℂ} (h : Aᴴ = A) (u v : ι → ℂ) : ip u (A *ᵥ v) = ip (A *ᵥ u) v := by
  unfold ip; rw [star_mulVec, h, dotProduct_mulVec]
theorem ip_orth {A : Matrix ι ι ℂ} (h : Aᴴ = A) {u v : ι → ℂ} {c c' : ℝ} (hu : A *ᵥ u = (c : ℂ) • u) (hv : A *ᵥ v = (c' : ℂ) • v)
    (hn : c ≠ c') : ip u v = 0 := by
  have h1 := ip_mv h u v
  rw [hu, hv, ip_smul, rsmul_ip] at h1
  have h2 : ((c' : ℂ) - c) * ip u v = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (by exact_mod_cast hn.symm))
/-- the square of the norm -/
def nsq (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)
theorem ip_self (v : ι → ℂ) : ip v v = (nsq v : ℂ) := by
  unfold ip nsq dotProduct; push_cast
  exact sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
theorem nsq_nonneg (v : ι → ℂ) : 0 ≤ nsq v := sum_nonneg fun _ _ => Complex.normSq_nonneg _
theorem nsq_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < nsq v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, mem_univ i, Complex.normSq_pos.2 hi⟩
end ip

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- if `(a - α - l - 1)(a - α + l) u = -l(l+1) r` with `a r = α r`, then `u` is a sum of eigenvectors to `α+l+1`, `α-l` and `r` -/
theorem comps {a : Matrix ι ι ℂ} {α l : ℝ} (hl : 0 < l) {u r : ι → ℂ} (hr : a *ᵥ r = (α : ℂ) • r)
    (h : a *ᵥ (a *ᵥ u) = (2 * (α : ℂ) + 1) • (a *ᵥ u) + ((l : ℂ) * (l + 1) - (α : ℂ) ^ 2 - α) • u - ((l : ℂ) * (l + 1)) • r) :
    ∃ x m : ι → ℂ, u = x + m + r ∧ a *ᵥ x = ((α + l + 1 : ℝ) : ℂ) • x ∧ a *ᵥ m = ((α - l : ℝ) : ℂ) • m ∧
      ∀ C : Matrix ι ι ℂ, C *ᵥ u = 0 → C *ᵥ r = 0 → C *ᵥ (a *ᵥ u) = 0 → C *ᵥ x = 0 ∧ C *ᵥ m = 0 := by
  have hk : (2 * (l : ℂ) + 1) * (2 * (l : ℂ) + 1)⁻¹ = 1 :=
    mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * l + 1 : ℝ) ≠ 0))
  generalize (2 * (l : ℂ) + 1)⁻¹ = k at hk
  generalize hw : a *ᵥ u = w at h
  refine ⟨k • (w - (α : ℂ) • r + ((l : ℂ) - α) • (u - r)), k • (((l : ℂ) + 1 + α) • (u - r) - (w - (α : ℂ) • r)), ?_, ?_, ?_, ?_⟩
  · have : k • (w - (α : ℂ) • r + ((l : ℂ) - α) • (u - r)) + k • (((l : ℂ) + 1 + α) • (u - r) - (w - (α : ℂ) • r)) + r
        = ((2 * (l : ℂ) + 1) * k) • (u - r) + r := by module
    rw [this, hk, one_smul]; abel
  · simp only [mulVec_smul, mulVec_add, mulVec_sub, hr, h, hw]; push_cast; module
  · simp only [mulVec_smul, mulVec_add, mulVec_sub, hr, h, hw]; push_cast; module
  · intro C h1 h2 h3
    simp [mulVec_smul, mulVec_add, mulVec_sub, h1, h2, h3]

/-- four commuting Hermitian angular momenta with spins `p-1/2, q-1/2, r-1/2, t-1/2` -/
structure Quad (P Q R D : Fin 3 → Matrix ι ι ℂ) (p q r t : ℝ) : Prop where
  hP : Su2 P
  hQ : Su2 Q
  hR : Su2 R
  hD : Su2 D
  QP : ∀ i j, Q i * P j = P j * Q i
  RP : ∀ i j, R i * P j = P j * R i
  DP : ∀ i j, D i * P j = P j * D i
  RQ : ∀ i j, R i * Q j = Q j * R i
  DQ : ∀ i j, D i * Q j = Q j * D i
  DR : ∀ i j, D i * R j = R j * D i
  cP : dot P P = ((p : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cQ : dot Q Q = ((q : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cR : dot R R = ((r : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  cD : dot D D = ((t : ℂ) ^ 2 - 1 / 4) • (1 : Matrix ι ι ℂ)
  sP : ∀ a, (P a)ᴴ = P a
  sQ : ∀ a, (Q a)ᴴ = Q a
  sR : ∀ a, (R a)ᴴ = R a
  sD : ∀ a, (D a)ᴴ = D a

theorem dot_herm {A B : Fin 3 → Matrix ι ι ℂ} (hA : ∀ a, (A a)ᴴ = A a) (hB : ∀ a, (B a)ᴴ = B a) (h : ∀ i j, B i * A j = A j * B i) :
    (dot A B)ᴴ = dot A B := by
  simp only [dot, conjTranspose_add, conjTranspose_mul, hA, hB, h]

/-- eigenvalue of `J_1·J_2` when the pair has spin `l` -/
noncomputable def al (p q l : ℝ) : ℝ := (l * (l + 1) - p ^ 2 - q ^ 2 + 1 / 2) / 2
/-- eigenvalue of `(J_1+J_2)·J_3` -/
noncomputable def sv (p q r t l : ℝ) : ℝ := (t ^ 2 - p ^ 2 - q ^ 2 - r ^ 2 + 1 / 2) / 2 - al p q l
/-- the numerator under the root in the matrix element -/
def GG (p q r t l : ℝ) : ℝ := ((p + q) ^ 2 - l ^ 2) * (l ^ 2 - (p - q) ^ 2) * (((r + t) ^ 2 - l ^ 2) * (l ^ 2 - (r - t) ^ 2))

namespace Quad
variable {P Q R D : Fin 3 → Matrix ι ι ℂ} {p q r t : ℝ} (h : Quad P Q R D p q r t)
include h

theorem tot_a (i : Fin 3) : Commute (P i + Q i + R i + D i) (dot P Q) :=
  ((rot_dot h.hP h.hQ h.QP i).add_left (commute_dot (h.RP i) (h.RQ i))).add_left (commute_dot (h.DP i) (h.DQ i))
theorem tot_b (i : Fin 3) : Commute (P i + Q i + R i + D i) (dot Q R) := by
  have := ((rot_dot h.hQ h.hR h.RQ i).add_left (commute_dot (fun j => (h.QP j i).symm) (fun j => (h.RP j i).symm))).add_left
    (commute_dot (h.DQ i) (h.DR i))
  rwa [show Q i + R i + P i + D i = P i + Q i + R i + D i by abel] at this
theorem tot_c (i : Fin 3) : Commute (P i + Q i + R i + D i) (dot P R) := by
  have := ((rot_dot h.hP h.hR h.RP i).add_left (commute_dot (h.QP i) (fun j => (h.RQ j i).symm))).add_left
    (commute_dot (h.DP i) (h.DR i))
  rwa [show P i + R i + Q i + D i = P i + Q i + R i + D i by abel] at this

theorem com_ab : dot P Q * dot Q R - dot Q R * dot P Q = (-I) • triple P Q R := by
  have h1 := comm_dot h.hQ (fun i j => (h.QP j i).symm) h.RQ (h.RP)
  rw [dot_comm (A := P) (B := Q) h.QP] at h1
  rw [h1, ← triple_cyc (A := R) (B := Q) (C := P) (fun i j => (h.RQ j i).symm) (fun i j => (h.RP j i).symm) |>.symm]
  rw [triple_cyc (A := P) (B := R) (C := Q) h.RP h.QP, triple_swap (A := P) (B := Q) (C := R) h.RQ]
  module
theorem com_ac : dot P Q * dot P R - dot P R * dot P Q = I • triple P Q R := comm_dot h.hP h.QP h.RP h.RQ

/-- `J_1·J_2 + J_2·J_3 + J_1·J_3` on vectors of total spin zero -/
theorem sum_abc {v : ι → ℂ} (hv : ∀ i, (P i + Q i + R i + D i) *ᵥ v = 0) :
    dot P Q *ᵥ v + (dot Q R *ᵥ v + dot P R *ᵥ v) = (((t ^ 2 - p ^ 2 - q ^ 2 - r ^ 2 + 1 / 2) / 2 : ℝ) : ℂ) • v := by
  have e : ∀ i, (P i + Q i + R i) *ᵥ v = -(D i *ᵥ v) := fun i => by
    have := hv i; rw [add_mulVec] at this; exact eq_neg_of_add_eq_zero_left this
  have c : ∀ i, (P i + Q i + R i) * D i = D i * (P i + Q i + R i) := fun i => by simp only [mul_add, add_mul, h.DP, h.DQ, h.DR]
  have f : ∀ i, ((P i + Q i + R i) * (P i + Q i + R i)) *ᵥ v = (D i * D i) *ᵥ v := fun i => by
    rw [← mulVec_mulVec, e, mulVec_neg, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_neg, neg_neg, mulVec_mulVec]
  have g : dot (fun i => P i + Q i + R i) (fun i => P i + Q i + R i) *ᵥ v = dot D D *ᵥ v := by
    simp only [dot, add_mulVec _ _ v, f]
  have k : dot (fun i => P i + Q i + R i) (fun i => P i + Q i + R i)
      = dot P P + dot Q Q + dot R R + (2 : ℂ) • (dot P Q + (dot Q R + dot P R)) := by
    simp only [dot, add_mul, mul_add, h.QP, h.RP, h.RQ]; module
  rw [k, h.cP, h.cQ, h.cR, h.cD] at g
  simp only [add_mulVec, smul_mulVec, one_mulVec] at g
  push_cast
  linear_combination (norm := module) (1 / 2 : ℂ) • g

/-- **matrix elements of `T = J_1·(J_2×J_3)`.** For a vector `v` of total spin zero on which the pair `1,2` has spin `l > 0`,
`T v = (i/2) ((l+1) x - l m)` with `x` of pair spin `l+1` and `m` of pair spin `l-1`, and `4 (4l²-1) l² |m|² = G(l) |v|²` -/
theorem elem {l : ℝ} (hl : 0 < l) {v : ι → ℂ} (hv : ∀ i, (P i + Q i + R i + D i) *ᵥ v = 0) (ha : dot P Q *ᵥ v = (al p q l : ℂ) • v) :
    ∃ x m : ι → ℂ, triple P Q R *ᵥ v = I • ((((l + 1) / 2 : ℝ) : ℂ) • x - ((l / 2 : ℝ) : ℂ) • m)
      ∧ dot P Q *ᵥ x = (al p q (l + 1) : ℂ) • x ∧ dot P Q *ᵥ m = (al p q (l - 1) : ℂ) • m
      ∧ (∀ i, (P i + Q i + R i + D i) *ᵥ x = 0) ∧ (∀ i, (P i + Q i + R i + D i) *ᵥ m = 0)
      ∧ 4 * (4 * l ^ 2 - 1) * l ^ 2 * nsq m = GG p q r t l * nsq v := by
  have hl0 : l * (l + 1) ≠ 0 := by positivity
  set α := al p q l with hα
  set s := sv p q r t l with hs
  obtain ⟨g, hg⟩ : ∃ g : ℝ, l * (l + 1) * g + (p ^ 2 - q ^ 2) * s = 0 := ⟨-((p ^ 2 - q ^ 2) * s) / (l * (l + 1)), by field_simp; ring⟩
  have hgc : (l : ℂ) * (l + 1) * g + ((p : ℂ) ^ 2 - (q : ℂ) ^ 2) * s = 0 := by exact_mod_cast hg
  have hαc : (α : ℂ) = ((l : ℂ) * (l + 1) - (p : ℂ) ^ 2 - (q : ℂ) ^ 2 + 1 / 2) / 2 := by rw [hα, al]; push_cast; ring
  have hsc : (s : ℂ) = ((t : ℂ) ^ 2 - (p : ℂ) ^ 2 - (q : ℂ) ^ 2 - (r : ℂ) ^ 2 + 1 / 2) / 2 - α := by rw [hs, sv]; push_cast; ring
  -- `b v + c v = s v`
  have hbc : dot Q R *ᵥ v + dot P R *ᵥ v = (s : ℂ) • v := by
    have := h.sum_abc hv
    rw [ha] at this
    rw [hsc]; push_cast at this
    linear_combination (norm := module) this
  have mab := congrArg (· *ᵥ v) h.com_ab
  have mac := congrArg (· *ᵥ v) h.com_ac
  have maT := congrArg (· *ᵥ v) (comm_aT h.hP h.hQ h.QP h.RP h.RQ)
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, ha, mulVec_smul, h.cP, h.cQ, one_mulVec, smul_mul_assoc, one_mul] at mab mac maT
  obtain ⟨u, hu⟩ : ∃ u, u = dot Q R *ᵥ v - dot P R *ᵥ v := ⟨_, rfl⟩
  have hB : dot Q R *ᵥ v = (1 / 2 : ℂ) • ((s : ℂ) • v + u) := by rw [← hbc, hu]; module
  have hC : dot P R *ᵥ v = (1 / 2 : ℂ) • ((s : ℂ) • v - u) := by rw [← hbc, hu]; module
  rw [hB] at mab maT
  rw [hC] at mac maT
  simp only [mulVec_smul, mulVec_add, mulVec_sub, ha] at mab mac maT
  have hT : triple P Q R *ᵥ v = I • ((1 / 2 : ℂ) • (dot P Q *ᵥ u - (α : ℂ) • u)) := by
    have e1 : I • ((-I) • triple P Q R *ᵥ v) = triple P Q R *ᵥ v := by rw [smul_smul]; simp
    rw [← e1, ← mab]; module
  have hq : dot P Q *ᵥ (dot P Q *ᵥ u) = (2 * (α : ℂ) + 1) • (dot P Q *ᵥ u) + ((l : ℂ) * (l + 1) - (α : ℂ) ^ 2 - α) • u
      - ((l : ℂ) * (l + 1)) • ((g : ℂ) • v) := by
    rw [hT] at maT
    simp only [mulVec_smul, mulVec_sub] at maT
    have e2 : I • ((1 / 2 : ℂ) • (dot P Q *ᵥ (dot P Q *ᵥ u) - (α : ℂ) • dot P Q *ᵥ u) - (α : ℂ) • ((1 / 2 : ℂ) • (dot P Q *ᵥ u - (α : ℂ) • u)))
        = I • ((1 / 2 : ℂ) • ((s : ℂ) • (α : ℂ) • v + dot P Q *ᵥ u) - (α : ℂ) • ((1 / 2 : ℂ) • ((s : ℂ) • v - u))
          + ((p : ℂ) ^ 2 - 1 / 4) • ((1 / 2 : ℂ) • ((s : ℂ) • v + u)) - ((q : ℂ) ^ 2 - 1 / 4) • ((1 / 2 : ℂ) • ((s : ℂ) • v - u))) := by
      rw [← maT]; module
    have e3 := smul_right_injective (ι → ℂ) I_ne_zero e2
    have e4 : ((l : ℂ) * (l + 1)) = 2 * α + (p : ℂ) ^ 2 + (q : ℂ) ^ 2 - 1 / 2 := by rw [hαc]; ring
    have e5 : ((l : ℂ) * (l + 1)) • ((g : ℂ) • v) = (-(((p : ℂ) ^ 2 - (q : ℂ) ^ 2) * s)) • v := by
      rw [smul_smul]; congr 1; linear_combination hgc
    rw [e5, e4]
    linear_combination (norm := module) (2 : ℂ) • e3
  obtain ⟨x, m, hxm, hx, hm, hcl⟩ := comps hl (by rw [mulVec_smul, ha, smul_comm]) hq
  have kv : ∀ i, (P i + Q i + R i + D i) *ᵥ u = 0 := fun i => by
    rw [hu, mulVec_sub, mulVec_mulVec, mulVec_mulVec, (h.tot_b i).eq, (h.tot_c i).eq, ← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      mulVec_zero, sub_zero]
  have kk := fun i => hcl (P i + Q i + R i + D i) (kv i) (by rw [mulVec_smul, hv, smul_zero])
    (by rw [mulVec_mulVec, (h.tot_a i).eq, ← mulVec_mulVec, kv, mulVec_zero])
  have hT2 : triple P Q R *ᵥ v = I • ((((l + 1) / 2 : ℝ) : ℂ) • x - ((l / 2 : ℝ) : ℂ) • m) := by
    rw [hT]; congr 1
    rw [hxm]; simp only [mulVec_add, mulVec_smul, hx, hm, ha]; push_cast; module
  have hB2 : dot Q R *ᵥ v = ((1 / 2 : ℝ) : ℂ) • (((s + g : ℝ) : ℂ) • v + (x + m)) := by rw [hB, hxm]; push_cast; module
  have hC2 : dot P R *ᵥ v = ((1 / 2 : ℝ) : ℂ) • (((s - g : ℝ) : ℂ) • v - (x + m)) := by rw [hC, hxm]; push_cast; module
  -- Hermitian operators and orthogonality
  have sa := dot_herm h.sP h.sQ h.QP
  have sb := dot_herm h.sQ h.sR h.RQ
  have sc := dot_herm h.sP h.sR h.RP
  have sT := triple_herm h.sP h.sQ h.sR h.QP h.RP h.RQ
  have o1 := ip_orth sa ha hx (by intro h'; linarith)
  have o2 := ip_orth sa hx ha (by intro h'; linarith)
  have o3 := ip_orth sa ha hm (by intro h'; linarith)
  have o4 := ip_orth sa hm ha (by intro h'; linarith)
  have o5 := ip_orth sa hx hm (by intro h'; linarith)
  have o6 := ip_orth sa hm hx (by intro h'; linarith)
  have iBB : ip (dot Q R *ᵥ v) (dot Q R *ᵥ v) = (((s : ℂ) + g) ^ 2 * ip v v + ip x x + ip m m) / 4 := by
    rw [hB2]; simp only [ip_smul, rsmul_ip, ip_add, add_ip, o1, o2, o3, o4, o5, o6]; push_cast; ring
  have iCC : ip (dot P R *ᵥ v) (dot P R *ᵥ v) = (((s : ℂ) - g) ^ 2 * ip v v + ip x x + ip m m) / 4 := by
    rw [hC2]; simp only [ip_smul, rsmul_ip, ip_add, add_ip, ip_sub, sub_ip, o1, o2, o3, o4, o5, o6]; push_cast; ring
  have iBC : ip (dot Q R *ᵥ v) (dot P R *ᵥ v) = (((s : ℂ) + g) * (s - g) * ip v v - ip x x - ip m m) / 4 := by
    rw [hB2, hC2]; simp only [ip_smul, rsmul_ip, ip_add, add_ip, ip_sub, sub_ip, o1, o2, o3, o4, o5, o6]; push_cast; ring
  have iCB : ip (dot P R *ᵥ v) (dot Q R *ᵥ v) = (((s : ℂ) + g) * (s - g) * ip v v - ip x x - ip m m) / 4 := by
    rw [hB2, hC2]; simp only [ip_smul, rsmul_ip, ip_add, add_ip, ip_sub, sub_ip, o1, o2, o3, o4, o5, o6]; push_cast; ring
  have ivB : ip v (dot Q R *ᵥ v) = ((s : ℂ) + g) * ip v v / 2 := by
    rw [hB2]; simp only [ip_smul, ip_add, o1, o3]; push_cast; ring
  have ivC : ip v (dot P R *ᵥ v) = ((s : ℂ) - g) * ip v v / 2 := by
    rw [hC2]; simp only [ip_smul, ip_add, ip_sub, o1, o3]; push_cast; ring
  have iTT : ip (triple P Q R *ᵥ v) (triple P Q R *ᵥ v) = (((l : ℂ) + 1) ^ 2 * ip x x + (l : ℂ) ^ 2 * ip m m) / 4 := by
    rw [hT2]; simp only [ip_smul, I_ip, rsmul_ip, ip_sub, sub_ip, o5, o6]; push_cast
    linear_combination (-(((l : ℂ) + 1) ^ 2 * ip x x + (l : ℂ) ^ 2 * ip m m) / 4) * I_sq
  have iBT : ip (dot Q R *ᵥ v) (triple P Q R *ᵥ v) = I * ((((l : ℂ) + 1) * ip x x - (l : ℂ) * ip m m) / 4) := by
    rw [hB2, hT2]; simp only [ip_smul, rsmul_ip, ip_sub, add_ip, o1, o3, o5, o6]; push_cast; ring
  have iTB : ip (triple P Q R *ᵥ v) (dot Q R *ᵥ v) = -(I * ((((l : ℂ) + 1) * ip x x - (l : ℂ) * ip m m) / 4)) := by
    rw [hB2, hT2]; simp only [ip_smul, I_ip, rsmul_ip, sub_ip, ip_add, o2, o4, o5, o6]; push_cast; ring
  have iCT : ip (dot P R *ᵥ v) (triple P Q R *ᵥ v) = -(I * ((((l : ℂ) + 1) * ip x x - (l : ℂ) * ip m m) / 4)) := by
    rw [hC2, hT2]; simp only [ip_smul, rsmul_ip, ip_sub, add_ip, sub_ip, o1, o3, o5, o6]; push_cast; ring
  have iTC : ip (triple P Q R *ᵥ v) (dot P R *ᵥ v) = I * ((((l : ℂ) + 1) * ip x x - (l : ℂ) * ip m m) / 4) := by
    rw [hC2, hT2]; simp only [ip_smul, I_ip, rsmul_ip, sub_ip, ip_sub, ip_add, o2, o4, o5, o6]; push_cast; ring
  have av : ∀ w, ip v (dot P Q *ᵥ w) = (α : ℂ) * ip v w := fun w => by rw [ip_mv sa, ha, rsmul_ip]
  -- first equation: `T²`
  have E1 := congrArg (fun X => ip v (X *ᵥ v)) (triple_sq h.hP h.hQ h.hR h.QP h.RP h.RQ)
  simp only [h.cP, h.cQ, h.cR, sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one, mul_sub, ha, mulVec_smul, ip_add, ip_sub, ip_smul, av] at E1
  rw [ip_mv sT v, ip_mv sb v (dot Q R *ᵥ v), ip_mv sc v (dot P R *ᵥ v), ip_mv sb v (dot P R *ᵥ v), ip_mv sc v (dot Q R *ᵥ v), iTT, iBB, iCC, iBC, iCB,
    ivB] at E1
  -- second equation: `[J_3·(J_2-J_1), T]`
  have tRQP : triple R Q P = -triple P Q R := by
    rw [triple_cyc (A := P) (B := R) (C := Q) h.RP h.QP, triple_swap (A := P) (B := Q) (C := R) h.RQ]
  have tPRQ : triple P R Q = -triple P Q R := triple_swap (A := P) (B := Q) (C := R) h.RQ
  have K1 := congrArg (fun X => ip v (X *ᵥ v)) (comm_aT h.hR h.hQ (fun i j => (h.RQ j i).symm) (fun i j => (h.RP j i).symm) (fun i j => (h.QP j i).symm))
  have K2 := congrArg (fun X => ip v (X *ᵥ v)) (comm_aT h.hP h.hR h.RP h.QP (fun i j => (h.RQ j i).symm))
  rw [tRQP, dot_comm (A := Q) (B := R) h.RQ, dot_comm (A := P) (B := Q) h.QP, dot_comm (A := P) (B := R) h.RP] at K1
  rw [tPRQ, dot_comm (A := Q) (B := R) h.RQ] at K2
  simp only [h.cP, h.cQ, h.cR, sub_mulVec, add_mulVec, neg_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, smul_mul_assoc, one_mul,
    mul_neg, neg_mul, ha, mulVec_smul, ip_add, ip_sub, ip_neg, ip_smul, av] at K1 K2
  rw [ip_mv sb v (triple P Q R *ᵥ v), ip_mv sT v (dot Q R *ᵥ v), ip_mv sc v (dot Q R *ᵥ v), iBT, iTB, iCB, ivB, ivC] at K1
  rw [ip_mv sc v (triple P Q R *ᵥ v), ip_mv sT v (dot P R *ᵥ v), ip_mv sc v (dot Q R *ᵥ v), iCT, iTC, iCB, ivB, ivC] at K2
  have E2 := mul_left_cancel₀ I_ne_zero (show I * (((l : ℂ) + 1) * ip x x - (l : ℂ) * ip m m) = I * _ from by
    refine Eq.trans ?_ ((mul_sub I _ _).trans (congrArg₂ (· - ·) K2.symm K1.symm)).symm; ring)
  refine ⟨x, m, hT2, by rw [hx]; congr 2; rw [hα]; unfold al; ring, by rw [hm]; congr 2; rw [hα]; unfold al; ring, fun i => (kk i).1,
    fun i => (kk i).2, ?_⟩
  apply Complex.ofReal_injective
  unfold GG
  push_cast
  rw [← ip_self, ← ip_self]
  rw [hsc, hαc] at E1 E2 hgc
  linear_combination 16 * (l : ℂ) ^ 2 * E1 - 8 * (l : ℂ) ^ 3 * E2 + (-4 * ip v v * l * (l - 1) * g
    + 2 * ip v v * ((l : ℂ) ^ 2 * p ^ 2 - (l : ℂ) ^ 2 * q ^ 2 - 2 * (l : ℂ) ^ 2 - l * p ^ 2 + l * q ^ 2 + (p : ℂ) ^ 2 * r ^ 2 - (p : ℂ) ^ 2 * t ^ 2
      - (q : ℂ) ^ 2 * r ^ 2 + (q : ℂ) ^ 2 * t ^ 2)) * hgc
end Quad
end QGVol
#print axioms QGVol.Quad.elem
