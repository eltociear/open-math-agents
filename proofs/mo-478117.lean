import OMAStatements.S_mo_478117
/-- Each clause follows by applying the twisting relations and cancelling the injective maps tC, tD. -/
theorem OMA.solution : type_of% @OMA.S_mo_478117.main := by
  intro A B C D _ _ _ _ f g h tA tB tC tD lA lB lC htC htD hgf hhg hf hg hh
  have key6 : ∀ x y, OMA.S_mo_478117.coneCycle g (h + lC) tC x y →
      (OMA.S_mo_478117.coneBoundary f (g + lB) tB x y ↔ ∃ a, x - f a ∈ tB.range) := by
    intro x y hc
    obtain ⟨hc1, hc2⟩ := hc
    constructor
    · rintro ⟨a, b, rfl, rfl⟩
      exact ⟨a, b, by simp⟩
    · rintro ⟨a, b, hb⟩
      refine ⟨a, b, by simp [hb], ?_⟩
      have hx : x = f a + tB b := by simp [hb]
      have h1 : g x = tC (g b + lB b) := by rw [hx, map_add, hgf, zero_add, hg]
      have h2 : tC (g b + lB b + y) = 0 := by rw [map_add, ← h1]; exact hc1
      have h3 : g b + lB b + y = 0 := htC (by rw [h2, map_zero])
      simp only [AddMonoidHom.add_apply]
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h3
  refine ⟨?_, ?_, ?_, ?_, ?_, key6, ?_⟩
  · intro a
    apply htC
    have := hg (f a + lA a)
    rw [← hf, hgf] at this
    rw [map_zero, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ← this]
  · intro b
    apply htD
    have := hh (g b + lB b)
    rw [← hg, hhg] at this
    rw [map_zero, AddMonoidHom.add_apply, AddMonoidHom.add_apply, ← this]
  · intro a; exact ⟨f a + lA a, (hf a).symm⟩
  · intro b; exact ⟨g b + lB b, (hg b).symm⟩
  · intro x
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨-c, ⟨?_, ?_⟩, ?_⟩
      · rw [← hc, map_neg, add_neg_cancel]
      · have : tD (h c + lC c) = 0 := by rw [← hh, hc, hhg]
        have : h c + lC c = 0 := htD (by rw [this, map_zero])
        simp only [AddMonoidHom.add_apply, map_neg]
        rw [this, neg_zero]
      · rintro y ⟨hy1, _⟩
        apply htC
        rw [map_neg, hc]
        exact eq_neg_of_add_eq_zero_right hy1
    · rintro ⟨y, ⟨hy1, _⟩, _⟩
      exact ⟨-y, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hy1).symm⟩
  · intro x y x' y' ⟨h1, h2⟩ ⟨h1', h2'⟩
    rw [key6 (x - x') (y - y') ⟨by rw [map_sub, map_sub, sub_add_sub_comm, h1, h1', sub_zero],
      by rw [map_sub, h2, h2', sub_zero]⟩]
