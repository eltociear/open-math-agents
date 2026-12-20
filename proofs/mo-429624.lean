import OMAStatements.S_mo_429624
open OMA.S_mo_429624 in
/-- Only the exceptional divisor (none) has degree ≤ 0, so F = cl (exc) = exc; (b,a) is an off-exceptional point; regularity forces f (b,a) = (a,b). -/
theorem OMA.solution : type_of% @OMA.S_mo_429624.main := by
  intro C P D a b hab d₁ d₂ m hd lies cl hcl regular hreg
  intro F
  have hpred : (fun x => ∃ d, incident a b lies d x ∧ degree d₁ d₂ m d ≤ 0) = exc a b := by
    funext x
    apply propext
    constructor
    · rintro ⟨d, hi, hdeg⟩
      cases d with
      | none => exact hi
      | some d =>
        have := hd d
        simp only [degree] at hdeg
        omega
    · intro hx
      exact ⟨none, hx, by simp only [degree]; omega⟩
  have hF : F = exc a b := by
    show cl _ = _
    rw [hpred, hcl]
  have hba : (b, a) ≠ (a, b) := by
    intro h
    exact hab (congrArg Prod.snd h)
  refine ⟨hF, ⟨.inl ⟨(b, a), hba⟩, ?_⟩, ?_, ?_⟩
  · rw [hF]; exact id
  · intro z h1 h2
    refine ⟨?_, ?_, Prod.swap_swap z⟩
    · intro h; apply h2; rw [← Prod.swap_swap z, h]; rfl
    · intro h; apply h1; rw [← Prod.swap_swap z, h]; rfl
  · rintro ⟨f, hf, hne, hsw⟩
    have := hreg f hf hsw (b, a) hba
    exact hne (b, a) hba this
