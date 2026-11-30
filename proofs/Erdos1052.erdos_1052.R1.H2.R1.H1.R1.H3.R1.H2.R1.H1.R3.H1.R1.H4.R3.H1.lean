import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3

-- Credit: @eltociear
-- The unitary divisors of n > 0 are its proper unitary divisors together with n itself
-- (n is coprime to n / n = 1), so their sum is (proper sum) + n = n + n = 2n.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3.H1 := by
  intro n ⟨hsum, hn⟩
  refine ⟨hn, ?_⟩
  have hn0 : n ≠ 0 := hn.ne'
  have hsplit : n.divisors.filter (fun d => d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hn hd) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
    · rintro (rfl | ⟨-, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn0⟩, by simp [Nat.div_self hn]⟩
      · exact ⟨⟨hd, hn0⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [hsplit, Finset.sum_insert hnot, hsum]
  ring
