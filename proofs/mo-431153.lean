import OMAStatements.S_mo_431153
import Mathlib

open OMA.S_mo_431153 in
/-- At a right-scattered point the delta derivative is a difference quotient and the rules are algebraic identities; at a right-dense point (σ = t) they are the usual sum and product rules. -/
theorem OMA.solution : type_of% @OMA.S_mo_431153.main := by
  intro T t σ hle f g f' g' hf hg
  unfold HasDeltaDerivAt at *
  by_cases h : t < σ
  · rw [if_pos h] at hf hg ⊢
    have hne : σ - t ≠ 0 := by linarith
    rw [if_pos h, if_pos h]
    subst hf hg
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · rw [if_neg h] at hf hg ⊢
    have e : σ = t := le_antisymm (not_lt.1 h) hle
    rw [if_neg h, if_neg h]
    subst e
    exact ⟨hf.add hg, hf.mul hg, (hf.mul hg).congr_deriv (by ring)⟩
