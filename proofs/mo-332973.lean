import OMAStatements.S_mo_332973
/-- Point count by `decide`; `F∘F` acts as scaling by `-7`, so `G` is scaling by `49` on cup
generators and hence everywhere; the rank inequality is arithmetic. -/
theorem OMA.solution : type_of% @OMA.S_mo_332973.main := by
  have hp : OMA.S_mo_332973.points = 8 := by decide
  refine ⟨by decide, hp, ?_⟩
  intro V W F G addV addW z o v w cup rankH rankW hF hv0 hz hcup hG hGo hGadd hwo hwadd hgen hH hW
  refine ⟨?_, by omega⟩
  have hFF : ∀ x, F (F x) = v (-7) x := by
    intro x; rw [hF, hp]; simp [hv0, hz]
  intro x
  obtain ⟨l, rfl⟩ := hgen x
  induction l with
  | nil => simp [hGo, hwo]
  | cons p l ih =>
    simp only [List.foldr_cons, hGadd, hwadd, ih, hG, hFF, hcup]
    rw [show ((-7 : Int) * -7) = 49 by decide]
