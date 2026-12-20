import OMAStatements.S_mo_291249
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-- Field identities by grind; the existence of q is q = x/s or y/t; the degree part fails by signs; the last part is solving a triangular system. -/
theorem OMA.solution : type_of% @OMA.S_mo_291249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ s t q z l m
    refine ⟨?_, ?_, ?_⟩
    · simp only [Prod.mk.injEq]; refine ⟨?_, ?_, trivial⟩ <;> grind
    · intro h; grind
    · intro h; grind
  · intro K _ s t x y hst
    constructor
    · intro h
      rcases hst with hs | ht
      · refine ⟨s⁻¹ * x, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · intro r hr; grind
      · refine ⟨t⁻¹ * y, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · intro r hr; grind
    · rintro ⟨q, ⟨h1, h2⟩, -⟩
      grind
  · rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
    simp only [OMA.S_mo_291249.deg] at h1 h2
    have hk : 0 < k := by
      rcases lt_trichotomy k 0 with h | h | h
      · nlinarith
      · subst h; omega
      · exact h
    nlinarith
  · intro a b
    refine ⟨a - b, b, ?_, ?_⟩
    · rw [Int.sub_add_cancel]
    · intro i j h
      simp only [Prod.mk.injEq] at h ⊢
      omega
