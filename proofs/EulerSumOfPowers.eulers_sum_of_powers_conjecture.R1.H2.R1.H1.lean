import OMAReductions.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1

-- Credit: @eltociear
-- k > 5 with 3 ∤ k and 4 ∤ k has a prime factor p ≥ 5 (k is odd, or k = 2 m with m odd).
-- Writing k = p q, a₀^k + a₁^k = b^k becomes x^p + y^p = z^p with x = a₀^q, y = a₁^q, z = b^q.
-- Dividing by g = gcd(x, y) (then g^p ∣ z^p, so g ∣ z) gives a coprime solution, which the
-- hypothesis excludes.

namespace OMA.EulerH2R1H1

private lemma red
    (hF : ∀ p x y z : ℕ, p.Prime → 5 ≤ p → 0 < x → 0 < y → 0 < z → x.Coprime y → x ^ p + y ^ p ≠ z ^ p)
    (p x y z : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ p + y ^ p = z ^ p) : False := by
  obtain ⟨g, hgd⟩ : ∃ g, Nat.gcd x y = g := ⟨_, rfl⟩
  have hg : 0 < g := hgd ▸ Nat.gcd_pos_of_pos_left _ hx
  have hcop : Nat.Coprime (x / g) (y / g) := hgd ▸ Nat.coprime_div_gcd_div_gcd (by rw [hgd]; exact hg)
  have hxg : g ∣ x := hgd ▸ Nat.gcd_dvd_left x y
  have hyg : g ∣ y := hgd ▸ Nat.gcd_dvd_right x y
  obtain ⟨x', rfl⟩ := hxg
  obtain ⟨y', rfl⟩ := hyg
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at hcop
  have hgz : g ∣ z := by
    have hd : g ^ p ∣ z ^ p := ⟨x' ^ p + y' ^ p, by rw [← h]; ring⟩
    exact (Nat.pow_dvd_pow_iff hp.ne_zero).mp hd
  obtain ⟨z', rfl⟩ := hgz
  have h' : x' ^ p + y' ^ p = z' ^ p := by
    have e : g ^ p * (x' ^ p + y' ^ p) = g ^ p * z' ^ p := by
      rw [mul_add, ← mul_pow, ← mul_pow, ← mul_pow]
      exact h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e
  have hx'0 : 0 < x' := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  have hy'0 : 0 < y' := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
  have hz'0 : 0 < z' := by
    rcases Nat.eq_zero_or_pos z' with h0 | h0
    · rw [h0, zero_pow hp.ne_zero] at h'
      have := pow_pos hx'0 p
      omega
    · exact h0
  exact hF p x' y' z' hp hp5 hx'0 hy'0 hz'0 hcop h'

private lemma big_prime_factor (k : ℕ) (hk : 5 < k) (h3 : ¬ 3 ∣ k) (h4 : ¬ 4 ∣ k) :
    ∃ p, p.Prime ∧ p ∣ k ∧ 5 ≤ p := by
  have bound : ∀ m : ℕ, m ≠ 1 → ¬ 2 ∣ m → ¬ 3 ∣ m → 5 ≤ m.minFac := by
    intro m hm1 hm2 hm3
    have hpr := Nat.minFac_prime hm1
    have h2 : m.minFac ≠ 2 := fun h => hm2 (h ▸ Nat.minFac_dvd m)
    have h3' : m.minFac ≠ 3 := fun h => hm3 (h ▸ Nat.minFac_dvd m)
    have h4' : m.minFac ≠ 4 := fun h => by rw [h] at hpr; norm_num at hpr
    have := hpr.two_le
    omega
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · have hm2 : ¬ 2 ∣ m := fun ⟨j, hj⟩ => h4 ⟨j, by omega⟩
    have hm3 : ¬ 3 ∣ m := fun ⟨j, hj⟩ => h3 ⟨2 * j, by omega⟩
    have hm1 : m ≠ 1 := by omega
    exact ⟨m.minFac, Nat.minFac_prime hm1, (Nat.minFac_dvd m).trans ⟨2, by omega⟩,
      bound m hm1 hm2 hm3⟩
  · have hk2 : ¬ 2 ∣ k := fun h => by
      obtain ⟨j, hj⟩ := hodd
      omega
    have hk1 : k ≠ 1 := by omega
    exact ⟨k.minFac, Nat.minFac_prime hk1, Nat.minFac_dvd k, bound k hk1 hk2 h3⟩

end OMA.EulerH2R1H1

theorem OMA.solution : OMA.R_EulerSumOfPowers_eulers_sum_of_powers_conjecture_R1_H2_R1.H1 := by
  intro hF k b hk h3 h4 a ha hsum
  obtain ⟨p, hp, ⟨q, rfl⟩, hp5⟩ := OMA.EulerH2R1H1.big_prime_factor k hk h3 h4
  rw [Fin.sum_univ_two] at hsum
  have e : ∀ t : ℕ, t ^ (p * q) = (t ^ q) ^ p := fun t => by rw [← pow_mul, mul_comm]
  rw [e, e, e] at hsum
  exact OMA.EulerH2R1H1.red hF p _ _ _ hp hp5 (pow_pos (ha 0) q) (pow_pos (ha 1) q) hsum
