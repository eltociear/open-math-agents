import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R2.H2.R1
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  intro S r p q hr hp hq hq7 hqp hpr hpd hS hchain
  have hmono : ∀ {a b : ℕ}, Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x) a b → b ≤ a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact le_of_lt (lt_of_lt_of_le hstep.2.1 ih)
  rcases Relation.ReflTransGen.cases_head hchain with heq | ⟨c, hpc, hcq⟩
  · omega
  · have hqc : q ≤ c := hmono hcq
    have hcS := hS c hpc.1
    have hpodd : Odd p := hp.odd_of_ne_two (by omega)
    have h2c : 2 * c ∣ 1 + p := by
      have h2 : 2 ∣ 1 + p := by
        obtain ⟨k, hk⟩ := hpodd
        exact ⟨k + 1, by omega⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two hcS.1).2 (by have := hcS.2; omega)) h2 hpc.2.2
    have h2cle : 2 * c ≤ 1 + p := Nat.le_of_dvd (by omega) h2c
    have hrodd : Odd r := hr.odd_of_ne_two (by omega)
    have h2p : 2 * p ∣ 1 + r := by
      have h2 : 2 ∣ 1 + r := by
        obtain ⟨k, hk⟩ := hrodd
        exact ⟨k + 1, by omega⟩
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes Nat.prime_two hp).2 (by omega)) h2 hpd
    have h2ple : 2 * p ≤ 1 + r := Nat.le_of_dvd (by omega) h2p
    refine ⟨by omega, by omega, h2ple, ?_⟩
    by_contra hlt
    have h25 : 25 ≤ r := by omega
    have h29 : r < 29 := by omega
    interval_cases r <;> norm_num at hr
