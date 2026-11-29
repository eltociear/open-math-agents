import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H2.R2
-- Credit: @eltociear

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro p e _ _ hmod he
  obtain ⟨k, rfl⟩ := he
  have h3 : ∀ k : ℕ, 3 ^ (2 * k + 1) % 4 = 3 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
      norm_num
  have h1 : p ^ (2 * k + 1) % 4 = 3 := by rw [Nat.pow_mod, hmod, h3]
  have h4 : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by
    norm_num
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 h4
