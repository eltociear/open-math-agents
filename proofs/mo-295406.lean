import OMAStatements.S_mo_295406
import Mathlib

namespace OMA.P_mo_295406
open OMA.S_mo_295406

theorem part1 (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) :
    a ^ 2 < 4 * (p : ℤ) := by
  refine lt_of_le_of_ne h fun heq => ?_
  rcases Int.even_or_odd' a with ⟨b, rfl | rfl⟩
  · have hb : b * b = (p : ℤ) := by nlinarith
    have hn : ((b.natAbs * b.natAbs : ℕ) : ℤ) = p := by
      rw [Nat.cast_mul, Int.natAbs_mul_self']; exact hb
    have hn' : b.natAbs * b.natAbs = p := by exact_mod_cast hn
    rw [← hn', Nat.prime_mul_iff] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h2] at h1; exact Nat.not_prime_one h1)
  · have : 4 * (b ^ 2 + b - p) = -1 := by nlinarith
    generalize b ^ 2 + b - p = k at this
    omega

theorem part2a {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) (hπ : π * π - (a : R) * π + (p : R) = 0)
    (m n : ℤ) (hmn : (m : R) + (n : R) * π = 0) : m = 0 ∧ n = 0 := by
  have hlt := part1 p a hp h
  have hid : (((m ^ 2 + a * n * m + p * n ^ 2 : ℤ)) : Polynomial ℤ) =
      (n : Polynomial ℤ) ^ 2 * (Polynomial.X * Polynomial.X - (a : Polynomial ℤ) * Polynomial.X
        + (p : Polynomial ℤ)) -
      ((m : Polynomial ℤ) + (n : Polynomial ℤ) * Polynomial.X) *
        ((n : Polynomial ℤ) * Polynomial.X - (m : Polynomial ℤ) - (a : Polynomial ℤ) * (n : Polynomial ℤ)) := by
    push_cast; ring
  have := congrArg (Polynomial.aeval (R := ℤ) π) hid
  simp only [map_sub, map_mul, map_add, map_pow, map_intCast, map_natCast,
    Polynomial.aeval_X] at this
  rw [hπ, hmn, mul_zero, zero_mul, sub_zero] at this
  have hz : m ^ 2 + a * n * m + p * n ^ 2 = 0 := by exact_mod_cast this
  have hn : n = 0 := by
    by_contra hn
    have : 0 < n ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * m + a * n)]
  subst hn
  refine ⟨?_, rfl⟩
  have : m ^ 2 = 0 := by simpa using hz
  exact pow_eq_zero_iff (by norm_num) |>.mp this

theorem part2b {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) (hπ : π * π - (a : R) * π + (p : R) = 0) :
    ZLinearIndep4 (nsFrobClasses π) := by
  intro c hc
  rw [Fin.sum_univ_four] at hc
  simp only [nsFrobClasses, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zero_add,
    smul_eq_mul, mul_one, mul_zero, Prod.mk_eq_zero] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at h2
  obtain ⟨h3, h4⟩ := part2a p a π hp h hπ (c 2) (c 3) h2
  intro i
  fin_cases i <;> simp_all

theorem part3 {M : Type} [AddCommGroup M] (w : Fin 4 → M) (hw : ZLinearIndep4 w) :
    ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  choose v hv using fun i => hφ (w i)
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply hw g
    have := congrArg φ hg
    rw [map_sum, map_zero] at this
    simpa only [map_zsmul, hv] using this
  have := hli.fintype_card_le_finrank
  simp at this

end OMA.P_mo_295406

open OMA.S_mo_295406 OMA.P_mo_295406 in
/-- 4p is not a square, so the Frobenius quadratic has negative discriminant and 1, π are
independent; lifting four independent classes to ℤ³ contradicts finrank 3; the traces are
finite computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_295406.main := by
  refine ⟨part1, fun p a π hp h hπ => ⟨part2a p a π hp h hπ, part2b p a π hp h hπ⟩, part3,
    fun p a π hp h hπ => part3 _ (part2b p a π hp h hπ), ?_, ?_⟩
  · have c2 : countE11 2 = 5 := by decide +kernel
    have c3 : countE11 3 = 5 := by decide +kernel
    have c5 : countE11 5 = 5 := by decide +kernel
    have c7 : countE11 7 = 10 := by decide +kernel
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      have h1 : (-4096 : ℚ) = 11 * z := by
        rw [div_eq_iff (by norm_num)] at hz; linarith
      have h2 : (-4096 : ℤ) = 11 * z := by exact_mod_cast h1
      omega
    · simp only [traceE11, c2, c3, c5, c7]
      norm_num
  · intro d mp mm rc rn h
    refine ⟨⟨d - rn, by omega⟩, ?_⟩
    rintro ρ ⟨k, rfl⟩
    omega
