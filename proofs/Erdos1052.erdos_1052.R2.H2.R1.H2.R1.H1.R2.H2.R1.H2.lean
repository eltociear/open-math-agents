import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R1

-- Credit: @eltociear
-- For odd p, p^e ≡ 1 (mod 4) when e is even (odd squares are 1 mod 4) or when p ≡ 1 (mod 4); then 1 + p^e = 2m with m odd, so its 2-adic valuation is 1.

namespace EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R1

theorem keyA : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) → (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 h
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : (p ^ e) % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [this]; simp
    · rw [Nat.pow_mod, h]; simp
  have hm : (1 + p ^ e) % 4 = 2 := by omega
  rw [Nat.factorization_def _ Nat.prime_two]
  obtain ⟨m, hm'⟩ : ∃ m, 1 + p ^ e = 2 * m ∧ ¬ 2 ∣ m := ⟨(1 + p ^ e) / 2, by omega, by omega⟩
  rw [hm'.1, padicValNat.mul (by norm_num) (by rintro rfl; exact hm'.2 (dvd_zero 2)),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd hm'.2]

end EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R1.H2 := EltQ_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R1.keyA
