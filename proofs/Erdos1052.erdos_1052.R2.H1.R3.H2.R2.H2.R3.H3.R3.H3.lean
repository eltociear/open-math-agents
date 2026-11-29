import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R3.H3.R3
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R3_H3_R3.H3 := by
  intro n ha hsum
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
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
  have hodd : Odd (1 + 2 ^ n.factorization 2) :=
    (Nat.even_pow.2 ⟨even_two, by omega⟩).one_add
  have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 hodd)
  rw [add_comm]
  exact hcop.dvd_of_dvd_mul_left hd'
