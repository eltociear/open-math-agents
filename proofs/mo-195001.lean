import OMAStatements.S_mo_195001
import Mathlib.Tactic
namespace OMA.P_mo_195001
theorem cont (n : ℕ) : OMA.S_mo_195001.continuant n = (n : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      simp only [OMA.S_mo_195001.continuant]
      rw [ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring
end OMA.P_mo_195001
/-- wind is an injective additive map up to the two-torsion analysis, computed coordinatewise; the continuant of length n equals n+1, giving 2k+1. -/
theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  refine ⟨?_, ?_, ?_⟩
  · intro T _
    have wneg : ∀ t : T, OMA.S_mo_195001.wind k (-t) =
        (-(OMA.S_mo_195001.wind k t).1, -(OMA.S_mo_195001.wind k t).2) := by
      intro t
      simp only [OMA.S_mo_195001.wind, Prod.mk.injEq]
      constructor
      · abel
      · rw [show -t + -t = -(t + t) by abel, smul_neg]; abel
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      constructor
      · rintro (h | h)
        · simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1] at h2
          exact Or.inl (add_left_cancel h2)
        · simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
          obtain ⟨h1, h2⟩ := h
          rw [h1, smul_neg, neg_add] at h2
          exact Or.inr (add_left_cancel h2)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (wneg t)
    · intro t
      constructor
      · intro h
        simp only [OMA.S_mo_195001.wind, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hu : (t + t) + (t + t) = 0 := by rw [eq_neg_iff_add_eq_zero] at h1; exact h1
        have h2' : (k • (t + t) + t) + (k • (t + t) + t) = 0 := by
          rw [eq_neg_iff_add_eq_zero] at h2; exact h2
        have key : ∀ a b : T, (a + b) + (a + b) = (a + a) + (b + b) := by intro a b; abel
        rw [key, ← smul_add, hu, smul_zero, zero_add] at h2'
        exact h2'
      · intro h
        have ht : -t = t := by rw [neg_eq_iff_add_eq_zero]; exact h
        simp only [OMA.S_mo_195001.wind, h, smul_zero, zero_add, neg_zero, ht]
    · intro H hH p
      constructor
      · rintro ⟨t, -, hp | hp⟩
        · exact ⟨t, hp⟩
        · exact ⟨-t, by rw [wneg]; exact hp⟩
      · rintro ⟨t, rfl⟩
        rcases hH t with h | h
        · exact ⟨t, h, Or.inl rfl⟩
        · refine ⟨-t, h, Or.inr ?_⟩
          rw [wneg]; simp
  · rw [OMA.P_mo_195001.cont]; push_cast; ring
  · rw [OMA.P_mo_195001.cont]; push_cast; omega
