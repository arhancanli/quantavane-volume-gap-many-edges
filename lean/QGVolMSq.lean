import QGVolAlg

/-! # The square of `J_1·(J_2×J_3)` and its commutators, for three commuting angular momenta of any spin -/

namespace QGVol
open Complex

section
variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem dot_comm {A B : Fin 3 → R} (h : ∀ i j, B i * A j = A j * B i) : dot B A = dot A B := by simp only [dot, h]

/-- the same vector with the axes permuted cyclically -/
def rot (A : Fin 3 → R) : Fin 3 → R := ![A 1, A 2, A 0]
theorem Su2.rot {A : Fin 3 → R} (h : Su2 A) : Su2 (rot A) := ⟨h.h12, h.h20, h.h01⟩
theorem dot_rot (A B : Fin 3 → R) : dot (rot A) (rot B) = dot A B := by
  change A 1 * B 1 + A 2 * B 2 + A 0 * B 0 = _; unfold dot; abel
theorem rot_comm {A B : Fin 3 → R} (h : ∀ i j, B i * A j = A j * B i) (i j : Fin 3) : rot B i * rot A j = rot A j * rot B i := by
  fin_cases i <;> fin_cases j <;> exact h _ _

section two
variable {p q : Fin 3 → R} (hp : Su2 p) (hq : Su2 q) (hc : ∀ i j, q i * p j = p j * q i)
include hp hq hc

/-- products of two components of `J_2×J_3` -/
theorem WW : (p 1 * q 2 - p 2 * q 1) * (p 1 * q 2 - p 2 * q 1) = dot p p * dot q q - dot p q * dot p q - dot p q
      - p 0 * p 0 * dot q q - q 0 * q 0 * dot p p + p 0 * dot p q * q 0 + q 0 * dot p q * p 0
    ∧ (p 1 * q 2 - p 2 * q 1) * (p 2 * q 0 - p 0 * q 2) = -(p 0 * p 1 * dot q q) - q 0 * q 1 * dot p p + p 0 * dot p q * q 1 + q 0 * dot p q * p 1
      + I • ((p 2 + q 2) * dot p q)
    ∧ (p 2 * q 0 - p 0 * q 2) * (p 1 * q 2 - p 2 * q 1) = -(p 1 * p 0 * dot q q) - q 1 * q 0 * dot p p + p 1 * dot p q * q 0 + q 1 * dot p q * p 0
      - I • ((p 2 + q 2) * dot p q) := by
  have hc' : ∀ i j x, q i * (p j * x) = p j * (q i * x) := fun i j x => swap' (hc i j) x
  have e10 := hq.e10; have e21 := hq.e21; have e20 := hq.e20
  have f10 := hq.f10; have f21 := hq.f21; have f20 := hq.f20
  have g10 := hp.f10; have g21 := hp.f21; have g20 := hp.f20
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [dot, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, hc, hc', e10, e21, e20, f10, f21, f20, g10, g21, g20,
      mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
    msI
end two

variable {A B C : Fin 3 → R} (hA : Su2 A) (hB : Su2 B) (hC : Su2 C) (hBA : ∀ i j, B i * A j = A j * B i)
  (hCA : ∀ i j, C i * A j = A j * C i) (hCB : ∀ i j, C i * B j = B j * C i)

include hA hB hC hBA hCA hCB in
/-- `T² = x(yz - b² - b) - z a² - y c² + abc + cba - (a+c)b` for `T = J_1·(J_2×J_3)`, `a = J_1·J_2`, `b = J_2·J_3`, `c = J_1·J_3` and
`x, y, z = J_1², J_2², J_3²` -/
theorem triple_sq : triple A B C * triple A B C = dot A A * (dot B B * dot C C - dot B C * dot B C - dot B C)
    - dot A B * dot A B * dot C C - dot A C * dot A C * dot B B + dot A B * dot B C * dot A C + dot A C * dot B C * dot A B
    - (dot A B + dot A C) * dot B C := by
  obtain ⟨w00, w01, w10⟩ := WW hB hC hCB
  obtain ⟨w11, w12, w21⟩ := WW hB.rot hC.rot (rot_comm hCB)
  obtain ⟨w22, w20, w02⟩ := WW hB.rot.rot hC.rot.rot (rot_comm (rot_comm hCB))
  simp only [dot_rot] at w11 w12 w21 w22 w20 w02
  change (B 2 * C 0 - B 0 * C 2) * (B 2 * C 0 - B 0 * C 2) = _ - B 1 * B 1 * _ - C 1 * C 1 * _ + B 1 * _ * C 1 + C 1 * _ * B 1 at w11
  change (B 2 * C 0 - B 0 * C 2) * (B 0 * C 1 - B 1 * C 0) = -(B 1 * B 2 * _) - C 1 * C 2 * _ + B 1 * _ * C 2 + C 1 * _ * B 2
    + I • ((B 0 + C 0) * _) at w12
  change (B 0 * C 1 - B 1 * C 0) * (B 2 * C 0 - B 0 * C 2) = -(B 2 * B 1 * _) - C 2 * C 1 * _ + B 2 * _ * C 1 + C 2 * _ * B 1
    - I • ((B 0 + C 0) * _) at w21
  change (B 0 * C 1 - B 1 * C 0) * (B 0 * C 1 - B 1 * C 0) = _ - B 2 * B 2 * _ - C 2 * C 2 * _ + B 2 * _ * C 2 + C 2 * _ * B 2 at w22
  change (B 0 * C 1 - B 1 * C 0) * (B 1 * C 2 - B 2 * C 1) = -(B 2 * B 0 * _) - C 2 * C 0 * _ + B 2 * _ * C 0 + C 2 * _ * B 0
    + I • ((B 1 + C 1) * _) at w20
  change (B 1 * C 2 - B 2 * C 1) * (B 0 * C 1 - B 1 * C 0) = -(B 0 * B 2 * _) - C 0 * C 2 * _ + B 0 * _ * C 2 + C 0 * _ * B 2
    - I • ((B 1 + C 1) * _) at w02
  have k0 : ∀ j, (B 1 * C 2 - B 2 * C 1) * A j = A j * (B 1 * C 2 - B 2 * C 1) := fun j => by
    simp only [sub_mul, mul_sub, mul_assoc, hCA, swap' (hBA _ j)]
  have k1 : ∀ j, (B 2 * C 0 - B 0 * C 2) * A j = A j * (B 2 * C 0 - B 0 * C 2) := fun j => by
    simp only [sub_mul, mul_sub, mul_assoc, hCA, swap' (hBA _ j)]
  have k2 : ∀ j, (B 0 * C 1 - B 1 * C 0) * A j = A j * (B 0 * C 1 - B 1 * C 0) := fun j => by
    simp only [sub_mul, mul_sub, mul_assoc, hCA, swap' (hBA _ j)]
  have kb : ∀ j, dot B C * A j = A j * dot B C := fun j => by
    simp only [dot, add_mul, mul_add, mul_assoc, hCA, swap' (hBA _ j)]
  have ky : ∀ j, dot B B * A j = A j * dot B B := fun j => by
    simp only [dot, add_mul, mul_add, mul_assoc, hBA, swap' (hBA _ j)]
  have kz : ∀ j, dot C C * A j = A j * dot C C := fun j => by
    simp only [dot, add_mul, mul_add, mul_assoc, hCA, swap' (hCA _ j)]
  unfold triple
  generalize dot B C = b at *
  generalize dot B B = y at *
  generalize dot C C = z at *
  generalize B 1 * C 2 - B 2 * C 1 = W0 at *
  generalize B 2 * C 0 - B 0 * C 2 = W1 at *
  generalize B 0 * C 1 - B 1 * C 0 = W2 at *
  have e : (A 0 * W0 + A 1 * W1 + A 2 * W2) * (A 0 * W0 + A 1 * W1 + A 2 * W2)
      = A 0 * (A 0 * (W0 * W0)) + A 0 * (A 1 * (W0 * W1)) + A 0 * (A 2 * (W0 * W2)) + A 1 * (A 0 * (W1 * W0)) + A 1 * (A 1 * (W1 * W1))
      + A 1 * (A 2 * (W1 * W2)) + A 2 * (A 0 * (W2 * W0)) + A 2 * (A 1 * (W2 * W1)) + A 2 * (A 2 * (W2 * W2)) := by
    have l0 : ∀ j x, W0 * (A j * x) = A j * (W0 * x) := fun j x => swap' (k0 j) x
    have l1 : ∀ j x, W1 * (A j * x) = A j * (W1 * x) := fun j x => swap' (k1 j) x
    have l2 : ∀ j x, W2 * (A j * x) = A j * (W2 * x) := fun j x => swap' (k2 j) x
    simp only [add_mul, mul_add, mul_assoc, l0, l1, l2]; abel
  rw [e, w00, w01, w02, w10, w11, w12, w20, w21, w22]
  have hBA' : ∀ i j x, B i * (A j * x) = A j * (B i * x) := fun i j x => swap' (hBA i j) x
  have hCA' : ∀ i j x, C i * (A j * x) = A j * (C i * x) := fun i j x => swap' (hCA i j) x
  have kb' : ∀ j x, b * (A j * x) = A j * (b * x) := fun j x => swap' (kb j) x
  have f10 := hA.f10; have f21 := hA.f21; have f20 := hA.f20
  simp only [dot, add_mul, mul_add, mul_sub, sub_mul, mul_neg, mul_assoc, hBA', hCA', kb', f10, f21, f20,
      mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
  msI

include hA hB hBA hCA hCB in
/-- `[a, T] = i (ab - ca + x b - y c)` -/
theorem comm_aT : dot A B * triple A B C - triple A B C * dot A B
    = I • (dot A B * dot B C - dot A C * dot A B + dot A A * dot B C - dot B B * dot A C) := by
  have hBA' : ∀ i j x, B i * (A j * x) = A j * (B i * x) := fun i j x => swap' (hBA i j) x
  have hCA' : ∀ i j x, C i * (A j * x) = A j * (C i * x) := fun i j x => swap' (hCA i j) x
  have hCB' : ∀ i j x, C i * (B j * x) = B j * (C i * x) := fun i j x => swap' (hCB i j) x
  have e10 := hB.e10; have e21 := hB.e21; have e20 := hB.e20
  have f10 := hA.f10; have f21 := hA.f21; have f20 := hA.f20
  have g10 := hB.f10; have g21 := hB.f21; have g20 := hB.f20
  simp only [dot, triple, add_mul, mul_add, mul_sub, sub_mul, mul_assoc, hBA, hCA, hCB, hBA', hCA', hCB', e10, e21, e20,
    f10, f21, f20, g10, g21, g20, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add, smul_smul]
  msI
end
end QGVol
#print axioms QGVol.triple_sq
#print axioms QGVol.comm_aT
