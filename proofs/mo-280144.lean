import OMAStatements.S_mo_280144
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Commute
namespace OMA.P_mo_280144

theorem binom {C : Type} [CommRing C] (A B : C) (hA : A ^ 2 = 0) :
    ∀ k : ℕ, (A + B) ^ (k + 1) = B ^ (k + 1) + ((k : C) + 1) * A * B ^ k := by
  intro k
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination ((k : C) + 1) * B ^ k * hA

end OMA.P_mo_280144

/-- Since A^2=0, (A+tB)^(3n) = t^(3n-1)(A+B)^(3n); comparing t=1,2 with the quadratic identity q(a+2b)=2q(a+b) gives 2^m = 2^(3n-1), impossible as 2m=3n. -/
theorem OMA.solution : type_of% @OMA.S_mo_280144.main := by
  intro n m hn hm C R V _ _ _ target source f ι q c degree A B a b hA hB hT hdeg hsrc hfA hfB hc hq hpar
  obtain ⟨M, hM⟩ : ∃ M, 3 * n = M + 1 := ⟨3 * n - 1, by omega⟩
  have hB' : B ^ (M + 1) = 0 := hM ▸ hB
  have key2 : (A + (B + B)) ^ (3 * n) = (2 : C) ^ M * (A + B) ^ (3 * n) := by
    rw [hM, OMA.P_mo_280144.binom A B hA, OMA.P_mo_280144.binom A (B + B) hA, hB',
      show B + B = 2 * B by ring, mul_pow, mul_pow, hB']
    ring
  have hfpow : ∀ (X : C) (x : V), f X = ι x → source ((ι x) ^ (2 * m)) = degree * target (X ^ (3 * n)) := by
    intro X x hX
    rw [← hsrc, map_pow f, hX, hm]
  have hqa : q a = 0 := by
    have h := hfpow A a hfA
    have : A ^ (3 * n) = 0 := by
      rw [show 3 * n = 2 + (3 * n - 2) by omega, pow_add, hA, zero_mul]
    rw [this, map_zero, mul_zero, hq] at h
    have := (mul_eq_zero.mp h).resolve_left hc
    exact pow_eq_zero_iff (by omega) |>.mp this
  have hqb : q b = 0 := by
    have h := hfpow B b hfB
    rw [hB, map_zero, mul_zero, hq] at h
    have := (mul_eq_zero.mp h).resolve_left hc
    exact pow_eq_zero_iff (by omega) |>.mp this
  have h1 := hfpow (A + B) (a + b) (by rw [map_add, hfA, hfB, map_add])
  have h2 := hfpow (A + (B + B)) (a + b + b) (by rw [map_add, map_add, hfA, hfB, map_add, map_add, add_assoc])
  rw [hq] at h1 h2
  have hpq : q (a + b + b) = 2 * q (a + b) := by
    have := hpar (a + b) b
    simp only [add_sub_cancel_right, hqa, hqb] at this
    linarith
  rw [key2, hpq] at h2
  have hsm : target ((2 : C) ^ M * (A + B) ^ (3 * n)) = (2 : ℚ) ^ M * target ((A + B) ^ (3 * n)) := by
    have : (2 : C) ^ M * (A + B) ^ (3 * n) = (2 ^ M : ℕ) • (A + B) ^ (3 * n) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [this, map_nsmul, nsmul_eq_mul]; push_cast; ring
  rw [hsm, mul_pow] at h2
  have hne : c * q (a + b) ^ m ≠ 0 := by rw [h1]; exact mul_ne_zero hdeg hT
  have h22 : (2 : ℚ) ^ m = 2 ^ M := by
    apply mul_right_cancel₀ hne
    linear_combination h2 - (2 : ℚ) ^ M * h1
  have h23 : (2 : ℕ) ^ m = 2 ^ M := by exact_mod_cast h22
  have := Nat.pow_right_injective (le_refl 2) h23
  omega
