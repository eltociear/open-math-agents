import OMAStatements.S_mo_455962
/-- Unfold pairing/symbol: isotropy is symmetry of the dual component; witnesses inr∘B and A = fst∘(X - Y); naturality from T-invariance of pairing. -/
theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  intro K V _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    simp only [OMA.S_mo_455962.isotropicLift, OMA.S_mo_455962.pairing, OMA.S_mo_455962.symbol,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, LinearMap.zero_apply]
    constructor
    · intro h x y; have := h x y; simp at this; exact add_neg_eq_zero.mp this
    · intro h x y; rw [h x y]; simp
  · intro B hB
    refine ⟨(LinearMap.inr K V (Module.Dual K V)).comp B, ?_, ?_⟩
    · intro x y
      simp [OMA.S_mo_455962.pairing, hB]
    · ext x; simp [OMA.S_mo_455962.symbol]
  · intro X Y
    constructor
    · intro h
      refine ⟨(LinearMap.fst K V (Module.Dual K V)).comp (X - Y), fun x => ?_⟩
      have h2 : (X x).2 = (Y x).2 := by
        have := congrArg (fun f => f x) h
        simpa [OMA.S_mo_455962.symbol] using this
      ext
      · simp
      · simp [h2]
    · rintro ⟨A, hA⟩
      ext x
      simp [OMA.S_mo_455962.symbol, hA x]
  · intro X Y a
    ext x
    simp [OMA.S_mo_455962.symbol]
  · intro T e hT hTe X Y hXY x y
    have := hT (X x) (y, 0)
    rw [hTe y] at this
    simp only [OMA.S_mo_455962.pairing, LinearMap.zero_apply] at this
    simp only [OMA.S_mo_455962.symbol, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, hXY]
    simpa using this
