import OMAReductions.R_oeis_a286758_R1

-- Credit: @eltociear
-- Write p - 1 = 2^m = A (m = 2^k ≥ 2, so A ≥ 4). Then sigma(p-1) = 2A - 1 and, since (p-1)p/2 = 2^(m-1)·p with p an odd prime, multiplicativity gives sigma((p-1)p/2) = (A - 1)(A + 2). The identity (2A-1)(2A+3) = 4(A-1)(A+2) + 5 shows that 2A - 1 dividing (A-1)(A+2) would force 2A - 1 ∣ 5, impossible for A ≥ 4.

namespace EltQ_oeis_a286758_R1

open OMA.S_oeis_a286758

theorem keyF : ∀ p : ℕ, p.Prime → (∃ k : ℕ, p = 2 ^ (2 ^ k) + 1) → 3 < p →
    ¬ sigma (p - 1) ∣ sigma ((p - 1) * p / 2) := by
  intro p hp ⟨k, hk⟩ h3
  have hm1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hm2 : 2 ≤ 2 ^ k := by
    by_contra h
    have h1 : 2 ^ k = 1 := by omega
    rw [h1] at hk; omega
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ k = j + 1 := ⟨2 ^ k - 1, by omega⟩
  have hsig : ∀ n, sigma n = ArithmeticFunction.sigma 1 n := fun n => by
    simp [sigma, ArithmeticFunction.sigma_one_apply]
  have hpow : ∀ t, ArithmeticFunction.sigma 1 (2 ^ t) = 2 ^ (t + 1) - 1 := by
    intro t
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow Nat.prime_two,
      Nat.geomSum_eq (le_refl 2)]
    simp
  have hsp : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]
  have hk' : p = 2 ^ (j + 1) + 1 := by rw [hk, hj]
  have hp1 : p - 1 = 2 ^ (j + 1) := by omega
  have htri : (p - 1) * p / 2 = 2 ^ j * p := by
    rw [hp1, pow_succ, show 2 ^ j * 2 * p = 2 * (2 ^ j * p) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have hcop : Nat.Coprime (2 ^ j) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  rw [hsig, hsig, htri, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    hp1, hpow, hpow, hsp]
  set A := 2 ^ (j + 1) with hAdef
  have hA4 : 4 ≤ A := by
    rw [hAdef]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ j + 1))
  have hpA : p = A + 1 := by rw [hAdef]; exact hk'
  have h2A : 2 ^ (j + 1 + 1) = 2 * A := by rw [hAdef, pow_succ]; ring
  rw [h2A, hpA]
  intro hd
  obtain ⟨B, hB⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  have key : (2 * A - 1) * (2 * A + 3) = 4 * ((2 ^ (j + 1) - 1) * (A + 1 + 1)) + 5 := by
    rw [← hAdef, hB]
    have e1 : 2 * (B + 1) - 1 = 2 * B + 1 := by omega
    have e2 : B + 1 - 1 = B := by omega
    rw [e1, e2]; ring
  have h5 : 2 * A - 1 ∣ 5 := by
    have h1 : 2 * A - 1 ∣ (2 * A - 1) * (2 * A + 3) := dvd_mul_right _ _
    rw [key] at h1
    exact (Nat.dvd_add_right (Dvd.dvd.mul_left hd 4)).mp h1
  have := Nat.le_of_dvd (by norm_num) h5
  omega

end EltQ_oeis_a286758_R1

theorem OMA.solution : OMA.R_oeis_a286758_R1.H1 := EltQ_oeis_a286758_R1.keyF
