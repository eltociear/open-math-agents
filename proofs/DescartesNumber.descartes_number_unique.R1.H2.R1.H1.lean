import OMAReductions.R_DescartesNumber_descartes_number_unique_R1_H2_R1

-- Credit: @eltociear
-- Write m = k * k and w = 4 t + 1. Oddness of m w makes k odd; w composite with w ≡ 1 (mod 4)
-- gives w ≥ 9, so t ≥ 2; k = 1 would force w = 1; gcd(k², w) = 1 gives gcd(k, w) = 1; and
-- σ(k²)(w + 1) = 2 k² w with w + 1 = 2 (2 t + 1) halves to σ(k²)(2 t + 1) = k²(4 t + 1).
-- The hypothesis then gives k²(4 t + 1) = 198585576189 = m w.

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_DescartesNumber_descartes_number_unique_R1_H2_R1.H1 := by
  intro h m w hD hsq hw4
  obtain ⟨⟨hw1, hwp⟩, hodd, hcop, hsig⟩ := hD
  obtain ⟨k, rfl⟩ := hsq
  have hkodd : Odd k := (Nat.odd_mul.mp (Nat.odd_mul.mp hodd).1).1
  obtain ⟨t, rfl⟩ : ∃ t, w = 4 * t + 1 := ⟨w / 4, by omega⟩
  have ht2 : 2 ≤ t := by
    by_contra hc
    push_neg at hc
    interval_cases t
    · omega
    · exact hwp (by norm_num)
  have hk1 : k ≠ 1 := by
    rintro rfl
    simp [ArithmeticFunction.sigma_one_apply] at hsig
    omega
  have hk3 : 3 ≤ k := by
    obtain ⟨j, hj⟩ := hkodd
    omega
  have hcop' : Nat.Coprime k (4 * t + 1) := Nat.Coprime.coprime_mul_right hcop
  have hsig' : σ 1 (k ^ 2) * (2 * t + 1) = k ^ 2 * (4 * t + 1) := by
    have e : σ 1 (k * k) * (4 * t + 1 + 1) = 2 * (σ 1 (k * k) * (2 * t + 1)) := by ring
    rw [e] at hsig
    rw [sq]
    have e2 : 2 * (k * k) * (4 * t + 1) = 2 * (k * k * (4 * t + 1)) := by ring
    rw [e2] at hsig
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hsig
  have := h k t hk3 hkodd ht2 ⟨by omega, hwp⟩ hcop' hsig'
  rw [DescartesNumber.descartesExample, ← this]
  ring
