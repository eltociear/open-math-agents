import OMAStatements.S_mo_479067
import Mathlib

namespace OMA.P_mo_479067
open Finset

lemma rearr : ∀ (m : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S.card = m →
    (∏ k ∈ range m, Nat.nth Nat.Prime k ≤ ∏ p ∈ S, p) ∧
    (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ k ∈ range m, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro S _ hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp
  | succ m ih =>
    intro S hP hS
    have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    set q := S.max' hne with hq
    have hqS : q ∈ S := S.max'_mem hne
    have hcard : (S.erase q).card = m := by
      rw [Finset.card_erase_of_mem hqS]; omega
    obtain ⟨ih1, ih2⟩ := ih (S.erase q) (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hcard
    have hcount : m ≤ Nat.count Nat.Prime q := by
      rw [Nat.count_eq_card_filter_range, ← hcard]
      apply Finset.card_le_card
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_le_of_ne (S.le_max' p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp),
        hP p (Finset.mem_of_mem_erase hp)⟩
    have hnth : Nat.nth Nat.Prime m ≤ q := by
      have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count (hP q hqS)
      rw [← h1]
      exact (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mpr hcount
    have hpos : 0 < Nat.nth Nat.Prime m := (Nat.prime_nth_prime m).pos
    constructor
    · rw [Finset.prod_range_succ, ← Finset.prod_erase_mul S (fun p => p) hqS]
      exact Nat.mul_le_mul ih1 hnth
    · rw [Finset.sum_range_succ, ← Finset.sum_erase_add S _ hqS]
      refine add_le_add ih2 ?_
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hnth)

lemma fact_le : ∀ m : ℕ, (m + 1).factorial ≤ ∏ k ∈ range m, Nat.nth Nat.Prime k := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, mul_comm]
    exact Nat.mul_le_mul ih (Nat.add_two_le_nth_prime m)

lemma exp_le_fact : ∀ n : ℕ, 6 ≤ n → Real.exp (n : ℝ) ≤ (n.factorial : ℝ) := by
  intro n hn
  have he := Real.exp_one_lt_d9
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : Real.exp ((6 : ℕ) : ℝ) = Real.exp 1 ^ 6 := (Real.exp_one_pow 6).symm
    rw [h1]
    have h2 : Real.exp 1 ^ 6 ≤ (2.72 : ℝ) ^ 6 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 6
    have h3 : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h3]
    refine h2.trans ?_
    norm_num
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    push_cast
    rw [Real.exp_add, mul_comm]
    have hn' : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_le_mul (by linarith) ih (Real.exp_pos _).le (by positivity)

lemma harm_le : ∀ m : ℕ, ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) ≤ Real.log ((m : ℝ) + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (0 : ℝ) < ((m : ℝ) + 2) / ((m : ℝ) + 1) := by positivity
    have h2 := Real.one_sub_inv_le_log_of_pos h1
    rw [Real.log_div (by positivity) (by positivity)] at h2
    have h3 : 1 - (((m : ℝ) + 2) / ((m : ℝ) + 1))⁻¹ = 1 / ((m : ℝ) + 2) := by
      field_simp
      ring
    rw [h3] at h2
    have h4 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [h4]
    linarith

end OMA.P_mo_479067

open OMA.P_mo_479067 Finset in
/-- Termwise Ramanujan bounds; induction on the largest prime factor compares the prime factors with the first m primes; then sum ≤ log(m+1) ≤ log log N via e^(m+1) ≤ (m+1)! ≤ N for m ≥ 5, and sum < 2 ≤ x + 1/x for m ≤ 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_479067.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N a_f a_ff h
    have hsq : ∀ p ∈ N.primeFactors, (a_f p) ^ 2 ≤ 4 := by
      intro p hp
      have h1 := abs_le.mp (h p hp).1
      nlinarith [h1.1, h1.2]
    have hpos : ∀ p ∈ N.primeFactors, (0 : ℝ) < (p : ℝ) := fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    constructor
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have h2 := abs_le.mp (h p hp).2
      have h3 := hsq p hp
      have h4 : |a_ff p - a_f p ^ 2| ≤ 8 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (a_f p), h2.1, h2.2]
      rw [abs_div, abs_of_pos (hpos p hp), mul_one_div]
      exact div_le_div_of_nonneg_right h4 (hpos p hp).le
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hsq p hp) (hpos p hp).le
  · intro N hN
    obtain ⟨h1, h2⟩ := rearr _ N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) rfl
    exact ⟨h1.trans (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)), h2⟩
  · intro N hN
    obtain ⟨h1, h2⟩ := rearr _ N.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) rfl
    have hprod : ∏ k ∈ range N.primeFactors.card, Nat.nth Nat.Prime k ≤ N :=
      h1.trans (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N))
    set m := N.primeFactors.card with hm
    have h3 : ∑ k ∈ range m, (1 : ℝ) / (Nat.nth Nat.Prime k : ℝ) ≤
        ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have := Nat.add_two_le_nth_prime k
      exact_mod_cast this
    have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have he := Real.exp_one_lt_d9
    have hlogN : 1 < Real.log (N : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      linarith
    have hx : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN
    by_cases hm5 : m ≤ 4
    · have h4 : ∑ k ∈ range m, (1 : ℝ) / ((k : ℝ) + 2) ≤ ∑ k ∈ range 4, (1 : ℝ) / ((k : ℝ) + 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm5)
          (fun k _ _ => by positivity)
      have h5 : ∑ k ∈ range 4, (1 : ℝ) / ((k : ℝ) + 2) ≤ 2 := by
        norm_num [Finset.sum_range_succ]
      have h6 : 2 ≤ Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ)) := by
        rw [← sub_nonneg]
        have : Real.log (Real.log (N : ℝ)) + 1 / Real.log (Real.log (N : ℝ)) - 2 =
            (Real.log (Real.log (N : ℝ)) - 1) ^ 2 / Real.log (Real.log (N : ℝ)) := by
          field_simp
          ring
        rw [this]
        positivity
      linarith
    · have hm6 : 6 ≤ m + 1 := by omega
      have h4 := exp_le_fact (m + 1) hm6
      have h5 : (((m + 1).factorial : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (fact_le m).trans hprod
      have h6 : ((m + 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) (h4.trans h5)
        rwa [Real.log_exp] at this
      have h7 : Real.log ((m : ℝ) + 1) ≤ Real.log (Real.log (N : ℝ)) := by
        apply Real.log_le_log (by positivity)
        push_cast at h6
        exact h6
      have h8 := harm_le m
      have h9 : 0 < 1 / Real.log (Real.log (N : ℝ)) := by positivity
      linarith
