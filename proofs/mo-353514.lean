import OMAStatements.S_mo_353514
-- Case analysis on small closed terms; Ω only β-steps to itself at the root.
namespace OMA.P_mo_353514
open OMA.S_mo_353514

theorem size_ge2 (t : Term) : 2 ≤ size t := by
  cases t <;> (simp [size]; try omega)

theorem closed0_ge4 (t : Term) (h : ClosedAt 0 t) : 4 ≤ size t := by
  cases t with
  | var n => simp [ClosedAt] at h
  | lam t => have := size_ge2 t; simp [size]; omega
  | app a b => have := size_ge2 a; have := size_ge2 b; simp [size]; omega

theorem cls (t : Term) (hc : ClosedAt 0 t) :
    (size t = 4 ∧ t = .lam (.var 0)) ∨ (size t = 6 ∧ t = .lam (.lam (.var 0))) ∨
    (size t = 7 ∧ t = .lam (.lam (.var 1))) ∨ 8 ≤ size t := by
  cases t with
  | var n => simp [ClosedAt] at hc
  | app a b =>
    simp [ClosedAt] at hc
    have := closed0_ge4 a hc.1; have := closed0_ge4 b hc.2
    right; right; right; simp [size]; omega
  | lam t1 =>
    simp [ClosedAt] at hc
    cases t1 with
    | var n =>
      simp [ClosedAt] at hc; subst hc; left; simp [size]
    | app a b =>
      have := size_ge2 a; have := size_ge2 b
      right; right; right; simp [size]; omega
    | lam t2 =>
      simp [ClosedAt] at hc
      cases t2 with
      | var n =>
        simp [ClosedAt] at hc
        rcases n with _ | _ | n
        · right; left; simp [size]
        · right; right; left; simp [size]
        · omega
      | lam t3 => have := size_ge2 t3; right; right; right; simp [size]; omega
      | app a b =>
        have := size_ge2 a; have := size_ge2 b
        right; right; right; simp [size]; omega

theorem nstep_var (n : ℕ) (u : Term) : ¬ Step (.var n) u := by
  intro h; cases h

theorem omega_step (u : Term) (h : Step omegaTerm u) : u = omegaTerm := by
  unfold omegaTerm at h
  cases h with
  | beta => simp [subst, omegaTerm]
  | appL h =>
    cases h with
    | lam h =>
      cases h with
      | appL h => exact absurd h (nstep_var _ _)
      | appR h => exact absurd h (nstep_var _ _)
  | appR h =>
    cases h with
    | lam h =>
      cases h with
      | appL h => exact absurd h (nstep_var _ _)
      | appR h => exact absurd h (nstep_var _ _)

end OMA.P_mo_353514

open OMA.S_mo_353514 OMA.P_mo_353514 in
/-- Case analysis on small closed terms; Ω only β-steps to itself at the root. -/
theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  have hrt : ∀ u, Relation.ReflTransGen Step omegaTerm u → u = omegaTerm := by
    intro u h
    induction h with
    | refl => rfl
    | tail _ hs ih => subst ih; exact omega_step _ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t hc
    rcases cls t hc with h | h | h | h <;> omega
  · intro t; constructor
    · rintro ⟨hc, hs⟩
      rcases cls t hc with h | h | h | h <;> first | exact h.2 | omega
    · rintro rfl; simp [ClosedAt, size]
  · intro u h
    cases h with
    | lam h => exact nstep_var _ _ h
  · intro t; constructor
    · rintro ⟨hc, hs⟩
      rcases cls t hc with h | h | h | h <;> first | exact h.2 | omega
    · rintro rfl; simp [ClosedAt, size]
  · intro u h
    cases h with
    | lam h => cases h with | lam h => exact nstep_var _ _ h
  · intro t; constructor
    · rintro ⟨hc, hs⟩
      rcases cls t hc with h | h | h | h <;> first | exact h.2 | omega
    · rintro rfl; simp [ClosedAt, size]
  · intro u h
    cases h with
    | lam h => cases h with | lam h => exact nstep_var _ _ h
  · refine ⟨by simp [omegaTerm, ClosedAt], by simp [omegaTerm, size], hrt, ?_⟩
    rintro ⟨u, hu, hn⟩
    rw [hrt u hu] at hn
    exact hn _ (by unfold omegaTerm; exact Step.beta _ _)
