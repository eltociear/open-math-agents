import OMAStatements.S_mo_373642
/-- All parts are finite computations; the coefficient identity reduces to counting a doubled word. -/
theorem OMA.solution : type_of% @OMA.S_mo_373642.main := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro u
  constructor
  · by_cases h1 : u = [7]
    · subst h1; decide +kernel
    · by_cases h2 : u = OMA.S_mo_373642.a
      · subst h2; decide +kernel
      · simp [OMA.S_mo_373642.coeff, OMA.S_mo_373642.y7, Ne.symm h1, Ne.symm h2]
  · by_cases h1 : u = [13]
    · subst h1; decide +kernel
    · by_cases h2 : u = OMA.S_mo_373642.b
      · subst h2; decide +kernel
      · simp [OMA.S_mo_373642.coeff, OMA.S_mo_373642.y13, Ne.symm h1, Ne.symm h2]
