import OMAStatements.S_mo_191073
/-- Direct computation of the Weierstrass invariants and points, plus elementary case analysis of the coset relation. -/
theorem OMA.solution : type_of% @OMA.S_mo_191073.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, OMA.S_mo_191073.modelE]
      norm_num
    · rw [WeierstrassCurve.Projective.equation_iff]
      simp [OMA.S_mo_191073.ptP, OMA.S_mo_191073.modelE]
    · rw [WeierstrassCurve.Projective.equation_iff]
      simp [OMA.S_mo_191073.ptQ, OMA.S_mo_191073.modelE]
      ring
    · funext i
      fin_cases i <;> simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY, OMA.S_mo_191073.ptP, OMA.S_mo_191073.modelE]
    · funext i
      fin_cases i <;> simp [WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY, OMA.S_mo_191073.ptQ, OMA.S_mo_191073.modelE]
      ring
  · intro K _
    refine ⟨fun c h => ?_, fun h2 c h => ?_⟩
    · have := congrFun h 2
      simp [OMA.S_mo_191073.ptP, OMA.S_mo_191073.neutral] at this
    · have := congrFun h 0
      simp [OMA.S_mo_191073.ptQ, OMA.S_mo_191073.neutral] at this
      exact h2 this
  · refine ⟨?_, ?_⟩
    · funext i
      fin_cases i <;> simp [OMA.S_mo_191073.ptQ, OMA.S_mo_191073.neutral] <;> decide
    · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, OMA.S_mo_191073.modelE]
      decide
  · intro A _ P Q
    have key : ∀ x y : A, OMA.S_mo_191073.sameClass (P, Q) (x, 0) (y, 0) ↔ x = y ∨ (x = y + P ∧ Q = 0) := by
      intro x y
      simp only [OMA.S_mo_191073.sameClass, Prod.mk_add_mk, Prod.mk.injEq, and_true, zero_add]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2.symm⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2.symm⟩
    refine ⟨key, fun hP => ⟨fun h hQ => ?_, fun hQ x y hxy => ?_⟩⟩
    · exact hP (by simpa using h P 0 ((key P 0).mpr (Or.inr ⟨by simp, hQ⟩)))
    · rcases (key x y).mp hxy with h | ⟨_, h⟩
      · exact h
      · exact absurd h hQ
  · intro R A V _ _ _ _ P Q
    refine ⟨fun z hz => ⟨z.2, ?_, ?_⟩, ⟨LinearMap.fst R V V, ?_⟩⟩
    · rcases hz with h | h
      · left; ext <;> simp [h]
      · right; ext <;> simp [h]
    · intro v hv
      rcases hv with h | h
      · rw [h]
      · rw [h]; simp
    · intro v w h
      rcases h with h | h
      · have := congrArg Prod.snd h
        simp at this
        simp [← this]
      · have := congrArg Prod.snd h
        simp at this
        simp [← this]
