import OMAStatements.S_mo_144285
/-- Counterexample p = 2, t = 3: the quotient is 1/55 at t but 72/55 at the reflected point 1/24. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144285.main) := by
  intro h
  have h2 := h 2 3 Nat.prime_two (by norm_num)
    (by norm_num [OMA.S_mo_144285.modelDenominator, OMA.S_mo_144285.eulerDenominator])
    (by norm_num [OMA.S_mo_144285.modelDenominator, OMA.S_mo_144285.eulerDenominator,
      OMA.S_mo_144285.reflect])
  norm_num [OMA.S_mo_144285.zetaQuotient, OMA.S_mo_144285.goodDenominator,
    OMA.S_mo_144285.modelDenominator, OMA.S_mo_144285.eulerDenominator,
    OMA.S_mo_144285.reflect] at h2
