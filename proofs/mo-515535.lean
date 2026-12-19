import OMAStatements.S_mo_515535

namespace OMA.P_mo_515535
open OMA.S_mo_515535

theorem restr_eq (φ ψ : ℝ →ₐ[ℝ] ℂ) : φ = ψ :=
  AlgHom.ext fun x => (φ.commutes x).trans (ψ.commutes x).symm

end OMA.P_mo_515535

/-- Case analysis on orbit representatives for the abstract criterion (self-pullback detects failure); for C over R the identity and conjugation pair breaks separation since conj ≠ id. -/
theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  open OMA.S_mo_515535 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y a b f ha hb hf
    constructor
    · intro hfix Z d g hd hg
      constructor
      · intro y z hs
        rcases hs with h | h
        · exact ⟨y, z, Or.inl rfl, Or.inl rfl, h.symm⟩
        · exact ⟨b y, z, Or.inr rfl, Or.inl rfl, by rw [hf, h]⟩
      · intro y z y' z' h1 h2 hy hz
        rcases hy with hy | hy <;> rcases hz with hz | hz
        · exact Or.inl ⟨hy, hz⟩
        · have hb' : b y = y := hfix y (by rw [hy, hz, hg, ← h1] at h2; exact h2.symm)
          exact Or.inr ⟨by rw [hy, hb'], hz⟩
        · have hb' : b y = y := hfix y (by rw [hy, hz, hf, ← h1] at h2; exact h2)
          exact Or.inl ⟨by rw [hy, hb'], hz⟩
        · exact Or.inr ⟨hy, hz⟩
    · intro h y hy
      have hs := (h b f hb hf).2 y y y (b y) rfl (by rw [hf, hy]) (Or.inl rfl) (Or.inr rfl)
      rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact h1.symm
  · intro u
    ext
    simp [bar]
  · intro u
    rfl
  · intro hs
    have h := hs (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (bar (AlgHom.id ℝ ℂ))
      (OMA.P_mo_515535.restr_eq _ _) (OMA.P_mo_515535.restr_eq _ _) (Or.inl rfl) (Or.inr rfl)
    have key : bar (AlgHom.id ℝ ℂ) ≠ AlgHom.id ℝ ℂ := by
      intro he
      have := congrArg (fun φ : ℂ →ₐ[ℝ] ℂ => φ Complex.I) he
      simp [bar, Complex.ext_iff] at this
      norm_num at this
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact key h2
    · exact key h1.symm
