import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3.H2.R3
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3_H2_R3.H3 := by
  intro n hn
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hsum
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hn0
  have h2 : 2 ∣ n := by
    by_contra h2
    have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
      rw [← hsum]
      have h1 : ∏ _p ∈ n.primeFactors, (2 : ℕ) ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := by rintro rfl; exact h2 (Nat.dvd_of_mem_primeFactors hp)
        have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k + 1, by omega⟩
      simpa [Finset.prod_const] using h1
    have hcard : n.primeFactors.card ≤ 1 := by
      by_contra hc
      have hc : 2 ≤ n.primeFactors.card := by omega
      have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 hc).trans hdvd
      norm_num at h4
      apply h2
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcard with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0] at hsum
      simp at hsum
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
      rw [hp] at hsum hself
      simp only [Finset.prod_singleton] at hsum hself
      have hn1 : n = 1 := by omega
      rw [hn1] at hp
      simp at hp
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2, hn0⟩
  refine ⟨Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2, ?_⟩
  have hd : (1 + 2 ^ n.factorization 2) ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hn_eq : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hd' : (1 + 2 ^ n.factorization 2) ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have e : 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) = 2 * n := by
      calc 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2)
          = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by ring
        _ = 2 * n := by rw [hn_eq]
    rw [e]; exact hd
  have hodd : Odd (1 + 2 ^ n.factorization 2) := by
    have hpos : n.factorization 2 ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2).ne'
    have : Even (2 ^ n.factorization 2) := (Nat.even_pow.2 ⟨even_two, hpos⟩)
    exact this.one_add
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd'
