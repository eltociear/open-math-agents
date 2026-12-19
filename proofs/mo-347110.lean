import OMAStatements.S_mo_347110
/-- Induct over point-class decompositions for trace invariance; `act s m = m` by the restriction
characterization, so the pairing is invariant. -/
theorem OMA.solution : type_of% @OMA.S_mo_347110.main := by
  intro G A B T H M P U V R cup apply m rest zero add addR one cl tr a b t h act point back tw untw
    hinj hm htw hact hcup happ hzero hadd hcl hgen htradd htrcl
  have key : ∀ s z, tr (h s z) = tr z := by
    intro s z
    obtain ⟨ps, rfl⟩ := hgen z
    induction ps with
    | nil => simp [hzero]
    | cons p ps ih => simp only [List.foldr_cons, hadd, hcl, htradd, htrcl, ih]
  refine ⟨key, ?_⟩
  intro s x y
  have hms : act s m = m := by
    apply hinj
    intro u l
    obtain ⟨fw, hfw, hr⟩ := hact s
    rw [hr, hm, hm, hfw, htw]
  rw [hcup]
  have e := congrArg tr (happ s m (cup x y))
  rw [hms, key] at e
  exact e.symm
