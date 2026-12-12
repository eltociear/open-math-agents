import OMAStatements.S_mo_272240
/-- If M were closed, the invariant measure ν' lives on M and represents the constant 1, so ν' = ν by injectivity, contradicting non-invariance of ν. -/
theorem OMA.solution : type_of% @OMA.S_mo_272240.main := by
  intro Γ X _ _ _ _ M rep ν ν' _ _ hnorm heq hinj hν hrep ⟨g, hg⟩ hν' hinv hcl
  rw [hcl.closure_eq] at hν'
  have h1 : rep ν' = fun _ => 1 := by
    funext γ
    have h := heq γ ν' γ
    rw [hinv γ] at h
    rw [h, inv_mul_cancel]
    exact hnorm ν' inferInstance
  have h2 : ν = ν' := hinj ν ν' inferInstance inferInstance hν hν' (hrep.trans h1.symm)
  subst h2
  exact hg (hinv g)
