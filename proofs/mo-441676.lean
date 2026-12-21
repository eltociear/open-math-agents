import OMAStatements.S_mo_441676

/-- Irreducibility: the open complement of a closed locus would meet the dense open locus where
the incidence holds by `phi_contains`; Part 2 by case analysis; Part 4 by induction on spans. -/
theorem OMA.solution : type_of% @OMA.S_mo_441676.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D T hirr hU hne hS
    have hall : ∀ w, OMA.S_mo_441676.ProjectedS D w := by
      intro w
      refine Classical.byContradiction fun hw => ?_
      obtain ⟨z, hzU, hzS⟩ := hirr _ _ hU hS hne ⟨w, hw⟩
      exact hzS ⟨D.phi z.val.2, D.phi_in_gamma _ hzU, D.phi_contains _ _ hzU z.property⟩
    refine ⟨hall, ?_⟩
    intro H L hG huniq p hp
    obtain ⟨L', hL', hin⟩ := hall ⟨(p, H), hp⟩
    rw [← huniq L' hL']
    exact hin
  · intro D TY hirr hU hne hZ H L hG p hp
    refine Classical.byContradiction fun hpL => ?_
    obtain ⟨z, hzU, hzZ⟩ := hirr _ _ hU hZ hne ⟨⟨(p, H, L), hp, hG⟩, hpL⟩
    apply hzZ
    show D.InL z.val.1 z.val.2.2
    rw [hzU.2]
    exact D.phi_contains _ _ hzU.1 z.property.1
  · refine ⟨?_, 0, trivial, 1, trivial, fun h => absurd (congrArg Fin.val h) (by decide)⟩
    rintro ⟨⟨p, H⟩, hp⟩
    cases H with
    | none => exact ⟨p, trivial, rfl⟩
    | some x => exact ⟨x, rfl, hp⟩
  · intro H_sp T h hirr husc
    have ha : ∀ U, T.IsOpen U → (∃ H, U H) → (∀ H, U H → 1 ≤ h H) → ∀ H, 1 ≤ h H := by
      intro U hU hne hUh H
      refine Classical.byContradiction fun hH => ?_
      obtain ⟨z, hzU, hz⟩ := hirr _ _ hU (husc 1) hne ⟨H, hH⟩
      exact hz (hUh z hzU)
    refine ⟨ha, fun H₀ h0 => ⟨?_, ⟨H₀, h0⟩, fun U hU hne hUh => ?_⟩⟩
    · have e : (fun H => h H = 0) = (fun x => ¬ (1 ≤ h x)) := by
        funext x
        apply propext
        omega
      rw [e]
      exact husc 1
    · have := ha U hU hne hUh H₀
      omega
  · intro K V R VS X₀ beta hspan hX v
    induction hspan v with
    | zero => exact beta.map_zero
    | cons a x y hx _ ih =>
      rw [beta.map_add, beta.map_smul, hX x hx, ih, R.mul_zero, R.zero_add]
