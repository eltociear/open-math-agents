import OMAStatements.S_mo_295615
import Mathlib
/-- Integer identities by decide; in characteristic 3, x^3 - 1 = (x - 1)^3 so x^3 = 1 forces x = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_295615.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro k _ _ x
    constructor
    · intro h
      have h3 : (x - 1) ^ 3 = 0 := by
        rw [sub_pow_char x 1, h, one_pow, sub_self]
      have h4 : x - 1 = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h3
      exact sub_eq_zero.mp h4
    · rintro rfl; simp
  · intro a b generic special ha hb hg hs
    subst hb hg hs
    have : a = 1 := by omega
    subst this
    decide
