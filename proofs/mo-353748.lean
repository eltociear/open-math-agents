import OMAStatements.S_mo_353748
/-- Parity/solving linear systems by hand; last part: all `sa (ca a)` vanish so `ra` is constantly false, same for `rb`, so xor never equals true. -/
theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, ?_⟩
      simp only [OMA.S_mo_353748.angles, Prod.mk.injEq, and_true]
      omega
    · rintro ⟨a, b, h⟩
      simp only [OMA.S_mo_353748.angles, Prod.mk.injEq] at h
      omega
  · intro x y
    refine ⟨y + 2 * x, -x, ?_, ?_⟩
    · simp only [Prod.mk.injEq]; constructor <;> omega
    · intro i j h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  · intro A B U V ra rb sa sb ca cb ha hb hsa hsb hall
    obtain ⟨a, b, h⟩ := hall true
    have h1 := ha a
    have h2 := hb b
    rw [hsa] at h1
    rw [hsb] at h2
    revert h h1 h2
    cases ra a <;> cases rb b <;> decide
