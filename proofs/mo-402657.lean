import OMAStatements.S_mo_402657
import Mathlib

namespace OMA.P_mo_402657

lemma sq_dvd_or (p d e : ℕ) (hp : p.Prime) (h : p ^ 3 ∣ d * e) : p * p ∣ d ∨ p * p ∣ e := by
  by_cases h1 : p ∣ d
  · obtain ⟨d', rfl⟩ := h1
    have h2 : p * p ∣ d' * e := by
      have h4 : p * (p * p) ∣ p * (d' * e) := by
        convert h using 1 <;> ring
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos h4
    by_cases h3 : p ∣ d'
    · left; exact Nat.mul_dvd_mul_left p h3
    · right
      have hc : Nat.Coprime (p ^ 2) d' :=
        Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h3)
      rw [← pow_two] at h2 ⊢
      exact hc.dvd_of_dvd_mul_left h2
  · right
    have hc : Nat.Coprime (p ^ 3) d :=
      Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd hp).2 h1)
    exact dvd_trans ⟨p, by ring⟩ (hc.dvd_of_dvd_mul_left h)

lemma nsq {p m : ℕ} (hp : p.Prime) (h : p * p ∣ m) : ¬ Squarefree m :=
  fun hsq => hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p h))

end OMA.P_mo_402657

open ArithmeticFunction in
/-- If p^3 divides n then every divisor pair has a non-squarefree member; for n = k^2 with k squarefree the only pair of squarefree divisors is (k,k) where the logarithm vanishes; for a prime the two terms each give -log p. -/
theorem OMA.solution : type_of% @OMA.S_mo_402657.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p hp h
    unfold OMA.S_mo_402657.f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    have hd' := (Nat.mem_divisors.1 hd).1
    have hn : d * (n / d) = n := Nat.mul_div_cancel' hd'
    rcases OMA.P_mo_402657.sq_dvd_or p d (n / d) hp (by rw [hn]; exact h) with h1 | h1
    · rw [moebius_eq_zero_of_not_squarefree (OMA.P_mo_402657.nsq hp h1)]; simp
    · rw [moebius_eq_zero_of_not_squarefree (OMA.P_mo_402657.nsq hp h1)]; simp
  · intro k hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
    unfold OMA.S_mo_402657.f
    rw [Finset.sum_eq_zero, mul_zero]
    intro d hd
    have hd' := (Nat.mem_divisors.1 hd).1
    have hn : d * (k ^ 2 / d) = k ^ 2 := Nat.mul_div_cancel' hd'
    by_cases h1 : Squarefree d
    · by_cases h2 : Squarefree (k ^ 2 / d)
      · have hdk : d ∣ k := (h1.dvd_pow_iff_dvd two_ne_zero).1 hd'
        have hek : k ^ 2 / d ∣ k :=
          (h2.dvd_pow_iff_dvd two_ne_zero).1 ⟨d, by rw [mul_comm]; exact hn.symm⟩
        have hle1 := Nat.le_of_dvd hk0 hdk
        have hle2 := Nat.le_of_dvd hk0 hek
        have h3 : k * k ≤ d * k := by
          calc k * k = d * (k ^ 2 / d) := by rw [hn, pow_two]
            _ ≤ d * k := Nat.mul_le_mul_left d hle2
        have hdeq : d = k := le_antisymm hle1 (Nat.le_of_mul_le_mul_right h3 hk0)
        subst hdeq
        have heq : d ^ 2 / d = d := by rw [pow_two, Nat.mul_div_cancel _ hk0]
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        rw [heq, div_self hd0, Real.log_one]; simp
      · rw [moebius_eq_zero_of_not_squarefree h2]; simp
    · rw [moebius_eq_zero_of_not_squarefree h1]; simp
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hlog : 0 < Real.log p := Real.log_pos hp1
    unfold OMA.S_mo_402657.f
    rw [hp.divisors, Finset.sum_pair hp.one_lt.ne]
    simp only [Nat.div_one, Nat.div_self hp.pos, moebius_apply_one, moebius_apply_prime hp]
    simp only [Nat.cast_one, one_div, div_one, Real.log_inv, abs_neg, abs_of_pos hlog]
    push_cast
    ring
