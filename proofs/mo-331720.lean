import OMAStatements.S_mo_331720
import Mathlib

namespace OMA.P_mo_331720

open ArithmeticFunction

theorem part1 (N : ℕ) (t : ℝ) :
    ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n),
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * t : ℂ) * Complex.I)‖ ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 : 0 < n := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    omega
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.norm_real,
    Real.norm_of_nonneg vonMangoldt_nonneg]
  have hre : (-(2 * (t : ℂ)) * Complex.I).re = 0 := by simp
  rw [hre, Real.rpow_zero, mul_one]

theorem part2 (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) ≤
      Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  have hset : (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n) =
      (Finset.Ioc 0 N).filter (fun n => ¬ Nat.Prime n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by omega, h2⟩, h3⟩
  have h1 : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Prime n), Λ n) =
      Chebyshev.psi N - Chebyshev.theta N := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, hset]
  rw [h1, Chebyshev.psi_eq_sum_mul_log_prime, Chebyshev.theta_eq_sum_primesLE_log,
    ← Finset.sum_sub_distrib]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hterm : ∀ p ∈ Nat.primesLE N,
      ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) - Real.log (p : ℝ) ≤
        if p * p ≤ N then Real.log (N : ℝ) else 0 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    by_cases hsq : p * p ≤ N
    · rw [if_pos hsq]
      have hb : ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (N : ℝ) := by
        refine Real.le_log_of_pow_le (by exact_mod_cast hpp.pos) ?_
        exact_mod_cast Nat.pow_log_le_self p (by omega)
      linarith
    · rw [if_neg hsq]
      have hl : Nat.log p N < 2 := by
        apply Nat.log_lt_of_lt_pow (by omega)
        rw [pow_two]
        omega
      have hl' : ((Nat.log p N : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hl
      nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hlogN
  have hsub : (Nat.primesLE N).filter (fun p => p * p ≤ N) ⊆ Finset.Icc 1 (Nat.sqrt N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primesLE hp.1).one_le, Nat.le_sqrt.mpr hp.2⟩
  have hcard : ((Nat.primesLE N).filter (fun p => p * p ≤ N)).card ≤ Nat.sqrt N := by
    have := Finset.card_le_card hsub
    simpa using this
  calc ((((Nat.primesLE N).filter (fun p => p * p ≤ N)).card : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ) := by
        exact_mod_cast hcard
    _ ≤ Real.sqrt (N : ℝ) := Real.nat_sqrt_le_real_sqrt

end OMA.P_mo_331720

/-- The triangle inequality with `|n^{-2it}| = 1`, and `ψ(N) - θ(N) = ∑_p (⌊log_p N⌋ - 1) log p`, where only primes `p ≤ √N` contribute and each contributes at most `log N`. -/
theorem OMA.solution : type_of% @OMA.S_mo_331720.main := by
  refine ⟨fun N t => OMA.P_mo_331720.part1 N t, fun N hN => OMA.P_mo_331720.part2 N hN, ?_⟩
  intro N t hN
  exact (OMA.P_mo_331720.part1 N t).trans (OMA.P_mo_331720.part2 N hN)
