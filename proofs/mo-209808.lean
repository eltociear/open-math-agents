import OMAStatements.S_mo_209808

open FirstOrder FirstOrder.Language

/-- Since `M₀` lies in every elementary submodel containing `A`, a Lascar arc is the same as having the same type over `M₀`, which is an equivalence relation. -/
theorem OMA.solution : type_of% @OMA.S_mo_209808.main := by
  intro L M _ A M₀ hA hmin
  have harc : ∀ a b : M, OMA.S_mo_209808.LascarArc (L := L) A a b ↔
      OMA.S_mo_209808.SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b
    constructor
    · rintro ⟨N, hN, h⟩ k φ c
      exact h k φ (fun i => ⟨(c i : M), hmin N hN (c i).2⟩)
    · intro h
      exact ⟨M₀, hA, h⟩
  have heq : Equivalence (OMA.S_mo_209808.SameTypeOver (L := L) (M₀ : Set M)) :=
    ⟨fun a k φ c => Iff.rfl, fun h k φ c => (h k φ c).symm,
      fun h₁ h₂ k φ c => (h₁ k φ c).trans (h₂ k φ c)⟩
  have hfun : OMA.S_mo_209808.LascarArc (L := L) A =
      OMA.S_mo_209808.SameTypeOver (L := L) (M₀ : Set M) := by
    funext a b
    exact propext (harc a b)
  have hgen : ∀ a b : M, Relation.EqvGen (OMA.S_mo_209808.LascarArc (L := L) A) a b ↔
      OMA.S_mo_209808.SameTypeOver (L := L) (M₀ : Set M) a b := by
    intro a b
    rw [hfun]
    exact heq.eqvGen_iff
  exact ⟨hgen, fun a b => (hgen a b).trans (harc a b).symm⟩
