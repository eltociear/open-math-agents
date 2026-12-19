import OMAStatements.S_mo_218156
open OMA.S_mo_218156 in
/-- The hypothesis is contradictory: cnfSAT is NP-complete by the definition of InNP and contains the empty word, which no strictly length-increasing sampler can output. -/
theorem OMA.solution : type_of% @OMA.S_mo_218156.main := by
  rintro ⟨W, _, hall⟩
  have hNPC : NPComplete cnfSAT :=
    ⟨⟨id, ⟨Turing.idComputableInPolyTime (id : Word → List Bool)⟩, fun _ => Iff.rfl⟩,
      fun _ hB => hB⟩
  obtain ⟨f, ⟨_, _, himg⟩, _, hlen⟩ := hall _ hNPC
  have hmem : ([] : Word) ∈ cnfSAT := ⟨[], rfl, fun _ => true, by simp⟩
  rw [← himg] at hmem
  obtain ⟨w, hw, hfw⟩ := hmem
  have := hlen w hw
  rw [hfw] at this
  simp at this
