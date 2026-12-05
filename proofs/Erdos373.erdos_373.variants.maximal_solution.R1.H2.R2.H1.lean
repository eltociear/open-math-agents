import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2
import Mathlib

/-!
# Short descending products are not of the form `2 ^ x * 6 ^ y * 120 ^ z`

For `n > 16` and `2 ≤ k ≤ 6`, if `n (n-1) ⋯ (n-k+1) = 2^x 6^y 120^z` then `n - 1` and `n` are
consecutive `5`-smooth numbers. Since they are coprime, one of six exponential equations
`p^e ± 1 = q^f r^g` (`{p, q, r} = {2, 3, 5}`) holds. In each, a large exponent `f` or `g` forces
`e` into a residue class modulo the order of `p`, which produces a divisor of `p^e ± 1` coprime
to `q r`; so `f, g` are bounded and `n - 1 ∈ {24, 80}`.
For `k ≥ 3` the product contains `23` or `79`; for `k = 2` the values `600` and `6480` are
excluded by comparing the powers of `5` and `3` with the size.
-/

namespace OMA.Sol_Erdos373_maximal_solution_R1_H2_R2_H1

theorem pow_mod_period (P M d e : ℕ) (hM : P ^ d % M = 1) :
    P ^ e % M = P ^ (e % d) % M := by
  conv_lhs => rw [← Nat.div_add_mod e d, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hM, one_pow, ← Nat.mul_mod, one_mul]

/-- If the residue of `P ^ e` modulo `M` is `c`, its residue modulo `π` is `c'`, provided this
holds on one common period `d`. -/
theorem key (P M π d c c' : ℕ) (hM : P ^ d % M = 1) (hπ : P ^ d % π = 1) (hd : 0 < d)
    (hcheck : ∀ r < d, P ^ r % M = c → P ^ r % π = c') (e : ℕ) (h : P ^ e % M = c) :
    P ^ e % π = c' := by
  rw [pow_mod_period P M d e hM] at h
  rw [pow_mod_period P π d e hπ]
  exact hcheck _ (Nat.mod_lt _ hd) h

theorem no_dvd2 (π q r a c : ℕ) (hq : Nat.Coprime π q) (hr : Nat.Coprime π r) (h1 : π ≠ 1)
    (h : π ∣ q ^ a * r ^ c) : False :=
  h1 (Nat.Coprime.eq_one_of_dvd ((hq.pow_right a).mul_right (hr.pow_right c)) h)

theorem no_dvd3 (π a b c : ℕ) (h2 : Nat.Coprime π 2) (h3 : Nat.Coprime π 3)
    (h5 : Nat.Coprime π 5) (h1 : π ≠ 1) (h : π ∣ 2 ^ a * 3 ^ b * 5 ^ c) : False :=
  h1 (Nat.Coprime.eq_one_of_dvd
    (((h2.pow_right a).mul_right (h3.pow_right b)).mul_right (h5.pow_right c)) h)

theorem smooth_of_dvd (d A B C : ℕ) (h : d ∣ 2 ^ A * 3 ^ B * 5 ^ C) :
    ∃ a b c, d = 2 ^ a * 3 ^ b * 5 ^ c := by
  obtain ⟨d1, d3, h1, h3, rfl⟩ := Nat.dvd_mul.mp h
  obtain ⟨e1, e2, h1', h2', rfl⟩ := Nat.dvd_mul.mp h1
  obtain ⟨a, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1'
  obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h2'
  obtain ⟨c, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp h3
  exact ⟨a, b, c, rfl⟩

theorem not_dvd_succ (p m : ℕ) (hp : 2 ≤ p) (h1 : p ∣ m) (h2 : p ∣ m + 1) : False := by
  have := (Nat.dvd_add_right h1).mp h2
  have := Nat.le_of_dvd one_pos this
  omega

/-- `3 ^ b * 5 ^ c + 1 = 2 ^ a`. -/
theorem eq1 (a b c : ℕ) (hm : 16 ≤ 3 ^ b * 5 ^ c) (h : 3 ^ b * 5 ^ c + 1 = 2 ^ a) : False := by
  have hb : b ≤ 1 := by
    by_contra hcon
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have e : 3 ^ (b' + 2) * 5 ^ c = 9 * (3 ^ b' * 5 ^ c) := by ring
    have h1 : 2 ^ a % 9 = 1 := by omega
    have h2 := key 2 9 7 6 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) a h1
    exact no_dvd2 7 3 5 (b' + 2) c (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hc : c ≤ 1 := by
    by_contra hcon
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    have e : 3 ^ b * 5 ^ (c' + 2) = 25 * (3 ^ b * 5 ^ c') := by ring
    have h1 : 2 ^ a % 25 = 1 := by omega
    have h2 := key 2 25 11 20 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) a h1
    exact no_dvd2 11 3 5 b (c' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  interval_cases b <;> interval_cases c <;> omega

/-- `2 ^ a + 1 = 3 ^ b * 5 ^ c`. -/
theorem eq2 (a b c : ℕ) (hm : 16 ≤ 2 ^ a) (h : 2 ^ a + 1 = 3 ^ b * 5 ^ c) : False := by
  have hb : b ≤ 2 := by
    by_contra hcon
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
    have e : 3 ^ (b' + 3) * 5 ^ c = 27 * (3 ^ b' * 5 ^ c) := by ring
    have h1 : 2 ^ a % 27 = 26 := by omega
    have h2 := key 2 27 19 18 26 18 (by norm_num) (by norm_num) (by norm_num) (by decide) a h1
    exact no_dvd2 19 3 5 (b' + 3) c (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hc : c ≤ 1 := by
    by_contra hcon
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    have e : 3 ^ b * 5 ^ (c' + 2) = 25 * (3 ^ b * 5 ^ c') := by ring
    have h1 : 2 ^ a % 25 = 24 := by omega
    have h2 := key 2 25 41 20 24 40 (by norm_num) (by norm_num) (by norm_num) (by decide) a h1
    exact no_dvd2 41 3 5 b (c' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hle : 3 ^ b * 5 ^ c ≤ 3 ^ 2 * 5 ^ 1 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hb) (Nat.pow_le_pow_right (by norm_num) hc)
  have ha : a < 6 := by
    by_contra hcon
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 6 ≤ a by omega)
    omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> omega

/-- `2 ^ a * 5 ^ c + 1 = 3 ^ b`. -/
theorem eq3 (a b c : ℕ) (hm : 16 ≤ 2 ^ a * 5 ^ c) (h : 2 ^ a * 5 ^ c + 1 = 3 ^ b) :
    2 ^ a * 5 ^ c = 80 := by
  have ha : a ≤ 4 := by
    by_contra hcon
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 5 := ⟨a - 5, by omega⟩
    have e : 2 ^ (a' + 5) * 5 ^ c = 32 * (2 ^ a' * 5 ^ c) := by ring
    have h1 : 3 ^ b % 32 = 1 := by omega
    have h2 := key 3 32 41 8 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) b h1
    exact no_dvd2 41 2 5 (a' + 5) c (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hc : c ≤ 1 := by
    by_contra hcon
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    have e : 2 ^ a * 5 ^ (c' + 2) = 25 * (2 ^ a * 5 ^ c') := by ring
    have h1 : 3 ^ b % 25 = 1 := by omega
    have h2 := key 3 25 11 20 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) b h1
    exact no_dvd2 11 2 5 a (c' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hle : 2 ^ a * 5 ^ c ≤ 2 ^ 4 * 5 ^ 1 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right (by norm_num) hc)
  have hb : b < 5 := by
    by_contra hcon
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 5 ≤ b by omega)
    omega
  interval_cases a <;> interval_cases c <;> interval_cases b <;> omega

/-- `3 ^ b + 1 = 2 ^ a * 5 ^ c`. -/
theorem eq4 (a b c : ℕ) (hm : 16 ≤ 3 ^ b) (h : 3 ^ b + 1 = 2 ^ a * 5 ^ c) : False := by
  have ha : a ≤ 2 := by
    by_contra hcon
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 3 := ⟨a - 3, by omega⟩
    have e : 2 ^ (a' + 3) * 5 ^ c = 8 * (2 ^ a' * 5 ^ c) := by ring
    have h1 : 3 ^ b % 8 = 7 := by omega
    have h2 := key 3 8 8 2 7 0 (by norm_num) (by norm_num) (by norm_num) (by decide) b h1
    omega
  have hc : c ≤ 1 := by
    by_contra hcon
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
    have e : 2 ^ a * 5 ^ (c' + 2) = 25 * (2 ^ a * 5 ^ c') := by ring
    have h1 : 3 ^ b % 25 = 24 := by omega
    have h2 := key 3 25 1181 20 24 1180 (by norm_num) (by norm_num) (by norm_num) (by decide)
      b h1
    exact no_dvd2 1181 2 5 a (c' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hle : 2 ^ a * 5 ^ c ≤ 2 ^ 2 * 5 ^ 1 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) (Nat.pow_le_pow_right (by norm_num) hc)
  have hb : b < 3 := by
    by_contra hcon
    have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show 3 ≤ b by omega)
    omega
  interval_cases b <;> omega

/-- `2 ^ a * 3 ^ b + 1 = 5 ^ c`. -/
theorem eq5 (a b c : ℕ) (hm : 16 ≤ 2 ^ a * 3 ^ b) (h : 2 ^ a * 3 ^ b + 1 = 5 ^ c) :
    2 ^ a * 3 ^ b = 24 := by
  have ha : a ≤ 3 := by
    by_contra hcon
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 4 := ⟨a - 4, by omega⟩
    have e : 2 ^ (a' + 4) * 3 ^ b = 16 * (2 ^ a' * 3 ^ b) := by ring
    have h1 : 5 ^ c % 16 = 1 := by omega
    have h2 := key 5 16 13 4 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) c h1
    exact no_dvd2 13 2 3 (a' + 4) b (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  have hb : b ≤ 1 := by
    by_contra hcon
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have e : 2 ^ a * 3 ^ (b' + 2) = 9 * (2 ^ a * 3 ^ b') := by ring
    have h1 : 5 ^ c % 9 = 1 := by omega
    have h2 := key 5 9 7 6 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide) c h1
    exact no_dvd2 7 2 3 a (b' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  interval_cases a <;> interval_cases b <;> omega

/-- `5 ^ c + 1 = 2 ^ a * 3 ^ b`. -/
theorem eq6 (a b c : ℕ) (hm : 16 ≤ 5 ^ c) (h : 5 ^ c + 1 = 2 ^ a * 3 ^ b) : False := by
  have ha : a ≤ 1 := by
    by_contra hcon
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    have e : 2 ^ (a' + 2) * 3 ^ b = 4 * (2 ^ a' * 3 ^ b) := by ring
    have h1 : 5 ^ c % 4 = 3 := by omega
    have h2 := key 5 4 4 1 3 0 (by norm_num) (by norm_num) (by norm_num) (by decide) c h1
    omega
  have hb : b ≤ 1 := by
    by_contra hcon
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have e : 2 ^ a * 3 ^ (b' + 2) = 9 * (2 ^ a * 3 ^ b') := by ring
    have h1 : 5 ^ c % 9 = 8 := by omega
    have h2 := key 5 9 7 6 8 6 (by norm_num) (by norm_num) (by norm_num) (by decide) c h1
    exact no_dvd2 7 2 3 a (b' + 2) (by decide) (by decide) (by norm_num)
      (Nat.dvd_of_mod_eq_zero (by omega))
  interval_cases a <;> interval_cases b <;> omega

/-- Consecutive `5`-smooth numbers `m, m + 1` with `m ≥ 16` are `24, 25` or `80, 81`. -/
theorem smooth_pair (m a b c a' b' c' : ℕ) (hm : 16 ≤ m) (h1 : m = 2 ^ a * 3 ^ b * 5 ^ c)
    (h2 : m + 1 = 2 ^ a' * 3 ^ b' * 5 ^ c') : m = 24 ∨ m = 80 := by
  have ha0 : a = 0 ∨ a' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine not_dvd_succ 2 m le_rfl ?_ ?_
    · rw [h1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 hcon.1) _) _
    · rw [h2]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 hcon.2) _) _
  have hb0 : b = 0 ∨ b' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine not_dvd_succ 3 m (by norm_num) ?_ ?_
    · rw [h1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 hcon.1) _) _
    · rw [h2]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self 3 hcon.2) _) _
  have hc0 : c = 0 ∨ c' = 0 := by
    by_contra hcon
    rw [not_or] at hcon
    refine not_dvd_succ 5 m (by norm_num) ?_ ?_
    · rw [h1]; exact Dvd.dvd.mul_left (dvd_pow_self 5 hcon.1) _
    · rw [h2]; exact Dvd.dvd.mul_left (dvd_pow_self 5 hcon.2) _
  rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl <;> rcases hc0 with rfl | rfl <;>
    simp only [pow_zero, one_mul, mul_one] at h1 h2
  · omega
  · subst h1; exact (eq6 _ _ _ hm h2).elim
  · subst h1; exact (eq4 _ _ _ hm h2).elim
  · subst h1; exact (eq1 _ _ _ hm h2).elim
  · subst h1; exact (eq2 _ _ _ hm h2).elim
  · subst h1; exact Or.inr (eq3 _ _ _ hm h2)
  · subst h1; exact Or.inl (eq5 _ _ _ hm h2)
  · omega

end OMA.Sol_Erdos373_maximal_solution_R1_H2_R2_H1

open OMA.Sol_Erdos373_maximal_solution_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R2.H1 := by
  intro n k x y z hn hk hk6 h
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
  have hsm : 2 ^ x * 6 ^ y * 120 ^ z = 2 ^ (x + y + 3 * z) * 3 ^ (y + z) * 5 ^ z := by
    have h6 : (6 : ℕ) ^ y = 2 ^ y * 3 ^ y := by
      show ((2 * 3 : ℕ)) ^ y = _
      exact mul_pow 2 3 y
    have h120 : (120 : ℕ) ^ z = 2 ^ (3 * z) * 3 ^ z * 5 ^ z := by
      show ((2 ^ 3 * 3 * 5 : ℕ)) ^ z = _
      rw [mul_pow, mul_pow, ← pow_mul]
    rw [h6, h120]; ring
  have hfac : (N + 2).descFactorial (K + 2) = (N + 2) * ((N + 1) * N.descFactorial K) := by
    rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
  rw [hfac] at h
  obtain ⟨a, b, c, h1⟩ := smooth_of_dvd (N + 1) (x + y + 3 * z) (y + z) z (by
    rw [← hsm, ← h]; exact Dvd.dvd.mul_left (dvd_mul_right _ _) _)
  obtain ⟨a', b', c', h2⟩ := smooth_of_dvd (N + 2) (x + y + 3 * z) (y + z) z (by
    rw [← hsm, ← h]; exact dvd_mul_right _ _)
  have hz : z ≤ 1 ∨ 14400 ≤ 2 ^ x * 6 ^ y * 120 ^ z := by
    by_contra hcon
    rw [not_or] at hcon
    have h120 := Nat.pow_le_pow_right (show 0 < 120 by norm_num) (show 2 ≤ z by omega)
    have hpos : 0 < 2 ^ x * 6 ^ y := by positivity
    have := Nat.le_mul_of_pos_left (120 ^ z) hpos
    omega
  rcases smooth_pair (N + 1) a b c a' b' c' (by omega) h1 h2 with hN | hN
  · obtain rfl : N = 23 := by omega
    rcases K with _ | K'
    · rw [Nat.descFactorial_zero] at h
      have hz1 : z ≤ 1 := by omega
      have hd : 25 ∣ 120 ^ z := by
        have hcop : Nat.Coprime 25 (2 ^ x * 6 ^ y) :=
          (Nat.Coprime.pow_right x (by decide)).mul_right (Nat.Coprime.pow_right y (by decide))
        exact hcop.dvd_of_dvd_mul_left ⟨24, by omega⟩
      interval_cases z <;> omega
    · have e : Nat.descFactorial 23 (K' + 1) = 23 * Nat.descFactorial 22 K' :=
        Nat.succ_descFactorial_succ 22 K'
      refine no_dvd3 23 (x + y + 3 * z) (y + z) z (by decide) (by decide) (by decide)
        (by decide) ?_
      rw [← hsm, ← h, e]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right 23 _) _) _
  · obtain rfl : N = 79 := by omega
    rcases K with _ | K'
    · rw [Nat.descFactorial_zero] at h
      have hz1 : z ≤ 1 := by omega
      have hy : 3 ≤ y := by
        by_contra hcon
        have hcop : Nat.Coprime 81 (2 ^ x) := Nat.Coprime.pow_right x (by decide)
        have hd : 81 ∣ 6 ^ y * 120 ^ z :=
          hcop.dvd_of_dvd_mul_left ⟨80, by rw [← mul_assoc]; omega⟩
        have hy2 : y ≤ 2 := by omega
        interval_cases y <;> interval_cases z <;> omega
      interval_cases z
      · exact no_dvd2 5 2 6 x y (by decide) (by decide) (by norm_num) ⟨1296, by omega⟩
      · have h6 := Nat.pow_le_pow_right (show 0 < 6 by norm_num) hy
        have h2' : 0 < 2 ^ x := by positivity
        have := le_trans h6 (Nat.le_mul_of_pos_left (6 ^ y) h2')
        omega
    · have e : Nat.descFactorial 79 (K' + 1) = 79 * Nat.descFactorial 78 K' :=
        Nat.succ_descFactorial_succ 78 K'
      refine no_dvd3 79 (x + y + 3 * z) (y + z) z (by decide) (by decide) (by decide)
        (by decide) ?_
      rw [← hsm, ← h, e]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (dvd_mul_right 79 _) _) _
