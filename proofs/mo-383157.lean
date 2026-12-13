import OMAStatements.S_mo_383157
import Mathlib

/-- Case split on whether the index sum vanishes; the surviving case is a polynomial identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_383157.main := by
  constructor
  · intro n m
    unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m = 0
    · have hm : m = -n := by omega
      subst hm
      rw [if_pos (by ring), if_pos (by ring)]
      push_cast
      ring
    · have h' : ¬ (m + n = 0) := by omega
      rw [if_neg h, if_neg h']
      simp
  · intro n m k
    unfold OMA.S_mo_383157.virasoroCocycle
    by_cases h : n + m + k = 0
    · have hk : k = -n - m := by omega
      subst hk
      rw [if_pos (by ring), if_pos (by ring), if_pos (by ring)]
      push_cast
      ring
    · have h2 : ¬ (m + k + n = 0) := by omega
      have h3 : ¬ (k + n + m = 0) := by omega
      rw [if_neg h, if_neg h2, if_neg h3]
      simp
