import OMAStatements.S_mo_434704
import Mathlib

namespace OMA.P_mo_434704

open OMA.S_mo_434704

/-- Entries of positive powers of the subregular Jordan matrix. -/
theorem pow_succ_apply (R : Type) [Ring R] (n k : ℕ) (i j : Fin n) :
    (subregularJordan R n ^ (k + 1)) i j =
      if i.1 + (k + 1) = j.1 ∧ j.1 < n - 1 then 1 else 0 := by
  induction k generalizing j with
  | zero => simp [subregularJordan]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    by_cases h : i.1 + (k + 1 + 1) = j.1 ∧ j.1 < n - 1
    · rw [if_pos h, Finset.sum_eq_single (⟨i.1 + (k + 1), by omega⟩ : Fin n)]
      · simp only [subregularJordan, Matrix.of_apply]
        rw [if_pos (by constructor <;> first | trivial | omega),
          if_pos (by constructor <;> first | trivial | omega), one_mul]
      · intro l _ hl
        rw [if_neg, zero_mul]
        rintro ⟨h1, _⟩
        apply hl
        ext
        exact h1.symm
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro l _
      simp only [subregularJordan, Matrix.of_apply]
      split_ifs with h1 h2
      · exfalso; omega
      all_goals simp

end OMA.P_mo_434704

open OMA.P_mo_434704 OMA.S_mo_434704 in
/-- The k-th power (k ≥ 1) has entry 1 exactly at (i, i+k) with i+k < n-1, giving nilpotency of index n-1, zero trace, and a nonzero (0, n-2) entry of the (n-2)-th power. -/
theorem OMA.solution : type_of% @OMA.S_mo_434704.main := by
  intro R _ _ n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have e : m + 2 - 1 = m + 1 := rfl
    rw [e, pow_succ_apply, if_neg (by omega)]
    rfl
  · rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    simp [subregularJordan]
  · intro h3 h
    obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
    have e : q + 1 + 2 - 2 = q + 1 := rfl
    rw [e] at h
    have h' := congrFun (congrFun h ⟨0, by omega⟩) ⟨q + 1, by omega⟩
    rw [pow_succ_apply, if_pos ⟨by simp, by show q + 1 < q + 1 + 2 - 1; omega⟩] at h'
    exact one_ne_zero h'
