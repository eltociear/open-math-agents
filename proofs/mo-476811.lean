import OMAStatements.S_mo_476811
open Polynomial in
/-- Coefficient algebra via X_pow_dvd_iff; fibers separated by the constant family X - s. -/
theorem OMA.solution : type_of% @OMA.S_mo_476811.main := by
  intro n hn
  refine ⟨fun R _ => ⟨?_, ?_⟩, fun k _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro a
    refine ⟨∑ j : Fin n, monomial j.val (a j), fun i => ?_⟩
    rw [finsetSum_coeff]
    simp [coeff_monomial, Fin.val_inj]
  · intro f g
    rw [X_pow_dvd_iff]
    constructor
    · intro h i
      have := h i.val i.isLt
      rwa [coeff_sub, sub_eq_zero] at this
    · intro h d hd
      rw [coeff_sub, sub_eq_zero]
      exact h ⟨d, hd⟩
  · rw [X_pow_dvd_iff]
    push Not
    exact ⟨1, by omega, by simp⟩
  · exact dvd_rfl
  · intro t a b
    rw [sub_eq_zero, pow_eq_zero_iff (by omega)]
  · intro s t h
    have hs : OMA.S_mo_476811.inFiber n s (C (X - C s)) := by
      simp [OMA.S_mo_476811.inFiber]
    have ht := (h _).1 hs
    simp only [OMA.S_mo_476811.inFiber, map_C, coe_evalRingHom, eval_sub, eval_X, eval_C] at ht
    rw [X_pow_dvd_iff] at ht
    have := ht 0 (by omega)
    rw [coeff_C_zero, sub_eq_zero] at this
    exact this.symm
