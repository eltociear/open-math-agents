import OMAStatements.S_mo_273939
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace OMA.P_mo_273939

open ArithmeticFunction

theorem factor (p k : ℕ) (hk : 1 ≤ k) :
    p ^ (k - 1) * (p + 1) ≤ ∑ i ∈ Finset.range (k + 1), p ^ i ∧
      (p ^ (k - 1) * (p + 1) = ∑ i ∈ Finset.range (k + 1), p ^ i ↔ k = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : p ^ m * (p + 1) + ∑ i ∈ Finset.range m, p ^ i =
      ∑ i ∈ Finset.range (m + 1 + 1), p ^ i := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
  have hpos : m ≠ 0 → 0 < ∑ i ∈ Finset.range m, p ^ i := by
    intro hm
    have := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.pos_of_ne_zero hm))
    simp only [pow_zero] at this
    omega
  refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hm
    have := hpos (by omega)
    omega
  · have hm : m = 0 := by omega
    subst hm
    simp at key ⊢

open OMA.S_mo_273939

theorem sigma_eq (n : ℕ) (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
  rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

theorem fac_pos (n p : ℕ) (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p := by
  have := Nat.support_factorization n ▸ hp
  rw [Finsupp.mem_support_iff] at this
  omega

theorem part2 (n : ℕ) : dedekindPsi n ≤ sigma 1 n := by
  by_cases hn : n = 0
  · simp [dedekindPsi, hn]
  rw [dedekindPsi, if_neg hn, sigma_eq n hn]
  exact Finset.prod_le_prod' fun p hp => (factor p _ (fac_pos n p hp)).1

theorem part3 (n : ℕ) (hn : n ≠ 0) : dedekindPsi n = sigma 1 n ↔ Squarefree n := by
  rw [dedekindPsi, if_neg hn, sigma_eq n hn, Nat.squarefree_iff_factorization_le_one hn]
  constructor
  · intro h p
    by_contra hlt
    replace hlt := not_le.mp hlt
    have hp : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have : ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1) <
        ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by
      refine Finset.prod_lt_prod (fun q hq => ?_) (fun q hq => (factor q _ (fac_pos n q hq)).1)
        ⟨p, hp, ?_⟩
      · have := (Nat.prime_of_mem_primeFactors hq).pos
        positivity
      · have h1 := factor p _ (fac_pos n p hp)
        exact lt_of_le_of_ne h1.1 (fun he => by have := h1.2.1 he; omega)
    omega
  · intro h
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := factor p _ (fac_pos n p hp)
    exact h1.2.2 (le_antisymm (h p) (fac_pos n p hp))

theorem part1 (n : ℕ) (hn : n ≠ 0) :
    (dedekindPsi n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 + (p : ℚ)⁻¹) := by
  have hn2 : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
    push_cast; rfl
  rw [hn2, dedekindPsi, if_neg hn]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  obtain ⟨m, hm⟩ : ∃ m, n.factorization p = m + 1 := ⟨_, (Nat.sub_add_cancel (fac_pos n p hp)).symm⟩
  rw [hm, Nat.add_sub_cancel, pow_succ]
  field_simp

end OMA.P_mo_273939

/-- Expand ψ and σ₁ multiplicatively over prime powers and compare p^(k-1)(p+1) with 1+p+…+p^k factorwise. -/
theorem OMA.solution : type_of% @OMA.S_mo_273939.main :=
  ⟨OMA.P_mo_273939.part1, OMA.P_mo_273939.part2, OMA.P_mo_273939.part3⟩
