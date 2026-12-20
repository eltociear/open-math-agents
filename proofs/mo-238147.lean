import OMAStatements.S_mo_238147
import Mathlib

namespace OMA.P_mo_238147
open OMA.S_mo_238147

lemma key (g : ℕ) (d : ℤ) : coeff g d < 0 ↔ d = -1 := by
  unfold coeff
  have hp : (0 : ℤ) < (2 : ℤ)^(2*g-3) := by positivity
  constructor
  · intro h
    have h2 : d * (d + 2) < 0 := by
      by_contra hc
      push Not at hc
      exact absurd h (not_lt.mpr (mul_nonneg hp.le hc))
    have : -2 < d := by nlinarith
    have : d < 0 := by nlinarith
    omega
  · rintro rfl
    norm_num

end OMA.P_mo_238147

open OMA.S_mo_238147 OMA.P_mo_238147 in
/-- coeff g d < 0 iff d = -1; if every index were in s the sum would be -n < 2g-2; otherwise put -1 on s, 2g-2+|s| at some j ∉ s, and 0 elsewhere. -/
theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  intro g n hg s hs
  simp only [key]
  constructor
  · rintro ⟨d, hsum, -, -, -, hd⟩
    by_contra hall
    push Not at hall
    have hall' : ∀ i, d i = -1 := fun i => (hd i).mpr (hall i)
    simp only [hall', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_neg, mul_one] at hsum
    omega
  · rintro ⟨j, hj⟩
    set c : ℤ := 2*(g:ℤ) - 2 + s.card
    refine ⟨fun i => (if i ∈ s then -1 else 0) + (if i = j then c else 0), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem]
      simp [c]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_mem]
      simp [c]; ring
    · obtain ⟨i, hi⟩ := hs
      refine ⟨i, ?_⟩
      have : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, this]
    · intro hall
      obtain ⟨i, hi⟩ := hs
      have := hall i
      have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hne] at this
    · intro i
      by_cases hi : i ∈ s
      · have : i ≠ j := fun h => hj (h ▸ hi)
        simp [hi, this]
      · by_cases hij : i = j
        · subst hij
          simp only [hi, if_false, if_true, zero_add, iff_false, c]
          omega
        · simp [hi, hij]
