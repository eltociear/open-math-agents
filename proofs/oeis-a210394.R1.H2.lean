import OMAReductions.R_oeis_a210394_R1

-- Credit: @eltociear
-- By Bertrand's postulate the (k+1)-th prime is at most twice the k-th, so by induction the k-th prime is at most S(k), the sum of the first k primes, for k ≥ 3; hence S(n) ≤ 2 S(n-1). A composite m ≤ S(n) is a·b with a = minFac m, a² ≤ m, so a ≤ b ≤ m/2 ≤ S(n-1); if a < b then a·b divides S(n-1)!, and if a = b then a and 2a ≤ S(n-1) (as S(n-1) ≥ 10) give a² ∣ a·2a ∣ S(n-1)!.

namespace EltQ_oeis_a210394_R1

open OMA.S_oeis_a210394 Nat

theorem nth_succ_le_two_mul (k : ℕ) : nth Nat.Prime (k + 1) ≤ 2 * nth Nat.Prime k := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hpk : (nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (nth Nat.Prime k) hpk.ne_zero
  have hc : k + 1 ≤ count Nat.Prime q := by
    have h1 : count Nat.Prime (nth Nat.Prime k + 1) = k + 1 := by
      rw [Nat.count_succ, Nat.count_nth_of_infinite hinf]; simp [hpk]
    rw [← h1]; exact Nat.count_monotone _ hlt
  calc nth Nat.Prime (k + 1) ≤ nth Nat.Prime (count Nat.Prime q) := Nat.nth_monotone hinf hc
    _ = q := Nat.nth_count hq
    _ ≤ _ := hle

theorem S_succ (k : ℕ) : S (k + 1) = S k + nth Nat.Prime k := by
  simp [S, Finset.sum_range_succ]

theorem S_three : S 3 = 10 := by
  simp [S, Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

theorem prime_le_S : ∀ k, 3 ≤ k → nth Nat.Prime k ≤ S k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [S_three, Nat.nth_prime_three_eq_seven]; norm_num
  | succ k hk ih =>
    rw [S_succ]
    have := nth_succ_le_two_mul k
    omega

theorem S_ge_ten : ∀ k, 3 ≤ k → 10 ≤ S k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [S_three]
  | succ k hk ih => rw [S_succ]; omega

theorem mul_dvd_fact {a b N : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ N) : a * b ∣ N.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b * (b - 1).factorial = b.factorial := by
    conv_rhs => rw [show b = (b - 1) + 1 by omega]
    rw [Nat.factorial_succ, show b - 1 + 1 = b by omega]
  have h3 : a * b ∣ b.factorial := by rw [← h2, mul_comm a b]; exact mul_dvd_mul_left b h1
  exact h3.trans (Nat.factorial_dvd_factorial hb)

theorem keyC : ∀ n m : ℕ, 4 ≤ n → S (n - 1) < m → m ≤ S n → ¬ m.Prime → m ∣ (S (n - 1)).factorial := by
  intro n m hn hlo hhi hnp
  set N := S (n - 1) with hN
  have hn' : n = (n - 1) + 1 := by omega
  have hSn : S n = N + nth Nat.Prime (n - 1) := by rw [hN, hn', S_succ]; simp
  have hpN : nth Nat.Prime (n - 1) ≤ N := prime_le_S (n - 1) (by omega)
  have hN10 : 10 ≤ N := S_ge_ten (n - 1) (by omega)
  have hm2 : 2 ≤ m := by omega
  set a := m.minFac with ha
  have hapr : a.Prime := Nat.minFac_prime (by omega)
  have ha2 : 2 ≤ a := hapr.two_le
  have hadvd : a ∣ m := Nat.minFac_dvd m
  have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ := hadvd
  have hab : a ≤ b := by nlinarith
  have hbN : b ≤ N := by nlinarith
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    have h2a : 2 * a ≤ N := by nlinarith
    have := mul_dvd_fact (by omega : 1 ≤ a) (by omega : a < 2 * a) h2a
    rw [hb]
    exact (Dvd.intro (2) (by ring)).trans this
  · rw [hb]; exact mul_dvd_fact (by omega) h hbN

end EltQ_oeis_a210394_R1

theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 := EltQ_oeis_a210394_R1.keyC
