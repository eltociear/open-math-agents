import OMAStatements.S_mo_426437
/-- With D = 0 and Green currents 0, 1, a principal divisor with zero finite part comes from f = ±1, whose Green current -log|f|^2 is 0 ≠ -1. -/
theorem OMA.solution : type_of% @OMA.S_mo_426437.main := by
  refine ⟨0, 0, 1, by norm_num, ?_⟩
  rintro ⟨f, hf⟩
  have h1 := congrArg Prod.fst hf
  have h2 := congrArg Prod.snd hf
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, OMA.S_mo_426437.principal] at h1 h2
  have hq0 : (f : ℚ) ≠ 0 := f.ne_zero
  have hfac : ∀ p, (f : ℚ).num.natAbs.factorization p = (f : ℚ).den.factorization p := by
    intro p
    by_cases hp : p.Prime
    · have := congrArg (fun F => F ⟨p, hp⟩) h1
      simp [OMA.S_mo_426437.finitePrincipal, Finsupp.comapDomain_apply] at this
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have heq : (f : ℚ).num.natAbs = (f : ℚ).den :=
    Nat.eq_of_factorization_eq (by simp [hq0]) (f : ℚ).den_ne_zero (fun p => hfac p)
  have hcop := (f : ℚ).reduced
  rw [heq, Nat.coprime_self] at hcop
  have hnum : (f : ℚ).num.natAbs = 1 := heq.trans hcop
  have habs : |((f : ℚ) : ℝ)| = 1 := by
    have hq' : (f : ℚ) = ((f : ℚ).num : ℚ) := ((Rat.den_eq_one_iff _).1 hcop).symm
    rw [hq']
    push_cast
    rw [← Int.cast_abs, Int.abs_eq_natAbs, hnum]
    simp
  have hc : ((f.val : ℚ) : ℝ) = ((f : ℚ) : ℝ) := rfl
  rw [hc, habs] at h2
  norm_num at h2
