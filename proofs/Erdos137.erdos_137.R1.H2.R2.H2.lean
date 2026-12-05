import OMAReductions.R_Erdos137_erdos_137_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos137_erdos_137_R1_H2_R2.H2 := by
  intro e a b p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hdvd, hne⟩ := hp
  have hpr := hpp.prime
  rcases (hpr.dvd_or_dvd hdvd) with h | h
  · rcases (hpr.dvd_or_dvd h) with h' | h'
    · -- p ∣ 2^(e+2)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow h')
      subst hp2
      have : 2 ^ 2 ∣ 2 ^ (e + 2) := pow_dvd_pow 2 (by omega)
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this _) _
    · -- p ∣ a^2
      have ha : p ∣ a := hpp.dvd_of_dvd_pow h'
      have : p ^ 2 ∣ a ^ 2 := pow_dvd_pow_of_dvd ha 2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
  · have hb : p ∣ b := hpp.dvd_of_dvd_pow h
    have : p ^ 2 ∣ b ^ 3 := (pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hb 3)
    exact Dvd.dvd.mul_left this _
