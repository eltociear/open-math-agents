import OMAStatements.S_mo_298868
import Mathlib
namespace OMA.P_mo_298868
open OMA.S_mo_298868

lemma pow_eq (n k : Nat) : natIntPow n k = (n : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [natIntPow, ih, pow_succ]

lemma maxDenom_le (fs : List (Int × Nat)) : ∀ p ∈ fs, p.2 ≤ maxDenom fs := by
  induction fs with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨a, k⟩ := q
    intro p hp
    simp only [maxDenom]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.le_max_left _ _
    · exact le_trans (ih p hp) (Nat.le_max_right _ _)

lemma comb_dvd (n M : Nat) (comb : List (Int × (Int × Nat))) (h : ∀ p ∈ comb, p.2.2 ≤ M) :
    (n : Int) ^ (nadLinComb n comb).2 ∣ (nadLinComb n comb).1 * (n : Int) ^ M := by
  induction comb with
  | nil => simp [nadLinComb]
  | cons p rest ih =>
    obtain ⟨c, x1, k⟩ := p
    have hk : k ≤ M := h _ List.mem_cons_self
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [nadLinComb, nadAdd, pow_eq]
    obtain ⟨t, ht⟩ := ih'
    refine ⟨c * x1 * (n : Int) ^ (M - k) + t, ?_⟩
    have hM : (n : Int) ^ M = (n : Int) ^ k * (n : Int) ^ (M - k) := by
      rw [← pow_add]; congr 1; omega
    linear_combination (c * x1 * (n : Int) ^ (nadLinComb n rest).2) * hM + (n : Int) ^ k * ht

end OMA.P_mo_298868

open OMA.S_mo_298868 OMA.P_mo_298868 in
/-- Direct computations: K₀ differences are represented by generator combinations, n•u = u makes
(n-1)u vanish, 1 - α_* on ℤ[1/n] is multiplication by (n-1)/n (geometric sums, coprimality of n-1 and n),
and combinations of elements with denominators ≤ n^M have value in n^{-M}ℤ. -/
theorem OMA.solution : type_of% @OMA.S_mo_298868.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro M gens hgen a b
    obtain ⟨c, hc, hca⟩ := hgen a
    obtain ⟨c', hc', hcb⟩ := hgen b
    exact ⟨c, c', hc, hc', M.zero, by simp only [hca, hcb]⟩
  · intro M n u hn hu
    refine ⟨u, ?_⟩
    simp only
    have h1 : M.add (monSmul M (n - 1) u) M.zero = monSmul M (n - 1) u := by
      rw [M.add_comm, M.zero_add]
    rw [h1, M.zero_add, M.zero_add]
    have : monSmul M n u = M.add (monSmul M (n - 1) u) u := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rfl
    rw [← this, hu]
  · intro n y hn h
    obtain ⟨y1, k⟩ := y
    simp only [NadEq, nadAdd, nadNeg, cuntzEndo, pow_eq] at h ⊢
    have hn' : (n : Int) - 1 ≠ 0 := by omega
    have hpk : (n : Int) ^ k ≠ 0 := pow_ne_zero _ (by omega)
    have : y1 * ((n : Int) ^ k * ((n : Int) - 1)) = 0 := by
      rw [pow_succ] at h; linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · simp [h']
    · exact absurd h' (mul_ne_zero hpk hn')
  · intro n a k hn
    refine ⟨(-a * (∑ i ∈ Finset.range k, (n : Int) ^ i) * n, k), ?_⟩
    simp only [NadEq, nadAdd, nadNeg, cuntzEndo, pow_eq]
    have hg := geom_sum_mul (n : Int) k
    linear_combination (a * (n : Int) ^ (k + (k + 1))) * hg
  · intro n a hn
    constructor
    · rintro ⟨⟨y1, j⟩, h⟩
      simp only [NadEq, nadAdd, nadNeg, cuntzEndo, pow_eq, pow_zero, mul_one] at h
      have hcop : IsCoprime ((n : Int) - 1) ((n : Int) ^ (j + (j + 1))) :=
        IsCoprime.pow_right ⟨-1, 1, by ring⟩
      have hdvd : ((n : Int) - 1) ∣ a * (n : Int) ^ (j + (j + 1)) := by
        rw [h, pow_succ]
        exact ⟨y1 * (n : Int) ^ j, by ring⟩
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_right hdvd
      exact ⟨q, hq⟩
    · rintro ⟨q, rfl⟩
      refine ⟨(q * n, 0), ?_⟩
      simp only [NadEq, nadAdd, nadNeg, cuntzEndo, pow_eq]
      ring
  · intro n fs comb hn hcomb h
    have hdvd := comb_dvd n (maxDenom fs) comb
      (fun p hp => maxDenom_le fs p.2 (hcomb p hp))
    simp only [NadEq, pow_eq] at h
    obtain ⟨t, ht⟩ := hdvd
    set e := (nadLinComb n comb).2
    set s := (nadLinComb n comb).1
    have hpe : (n : Int) ^ e ≠ 0 := pow_ne_zero _ (by omega)
    have h2 : (n : Int) ^ e * 1 = (n : Int) ^ e * (t * n) := by
      rw [mul_one]
      calc (n : Int) ^ e = 1 * (n : Int) ^ e := (one_mul _).symm
        _ = s * (n : Int) ^ (maxDenom fs + 1) := h
        _ = s * (n : Int) ^ maxDenom fs * n := by rw [pow_succ]; ring
        _ = (n : Int) ^ e * (t * n) := by rw [ht]; ring
    have h3 := mul_left_cancel₀ hpe h2
    have : (n : Int) ∣ 1 := ⟨t, by rw [h3]; ring⟩
    have := Int.le_of_dvd one_pos this
    omega
