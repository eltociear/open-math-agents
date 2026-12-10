import OMAStatements.S_mo_169152
import Mathlib

open OMA.S_mo_169152 in
theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β γ δ hpb
  obtain ⟨hcomm, huniv⟩ := hpb
  have hP : α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) := by
    ext p
    exact p.2
  obtain ⟨χ, ⟨hχ1, hχ2⟩, hχu⟩ := huniv (pullbackSubalgebra α β) (pullbackFst α β)
    (pullbackSnd α β) hP
  have h1 : ∀ p : pullbackSubalgebra α β, γ (χ p) = p.1.1 := fun p =>
    DFunLike.congr_fun hχ1 p
  have h2 : ∀ p : pullbackSubalgebra α β, δ (χ p) = p.1.2 := fun p =>
    DFunLike.congr_fun hχ2 p
  have hσ : ∀ x : X, ((comparisonMap α β γ δ hcomm x : pullbackSubalgebra α β) : A × B)
      = (γ x, δ x) := fun x => rfl
  obtain ⟨k, -, hku⟩ := huniv X γ δ hcomm
  have hid : χ.comp (comparisonMap α β γ δ hcomm) = NonUnitalStarAlgHom.id ℂ X := by
    have e1 := hku (χ.comp (comparisonMap α β γ δ hcomm)) ⟨by
      ext x
      exact h1 _, by
      ext x
      exact h2 _⟩
    have e2 := hku (NonUnitalStarAlgHom.id ℂ X) ⟨by ext x; rfl, by ext x; rfl⟩
    rw [e1, e2]
  have hid' : ∀ x : X, χ (comparisonMap α β γ δ hcomm x) = x := fun x =>
    DFunLike.congr_fun hid x
  have hcx : ∀ x : X, α (γ x) = β (δ x) := fun x => DFunLike.congr_fun hcomm x
  refine ⟨⟨χ, ⟨hχ1, hχ2, hid, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    · exact h1 p
    · exact h2 p
  · rintro χ' ⟨a1, a2, -, -⟩
    exact hχu χ' ⟨a1, a2⟩
  · intro x hx1 hx2
    have e : comparisonMap α β γ δ hcomm x = 0 := by
      apply Subtype.ext
      exact Prod.ext hx1 hx2
    rw [← hid' x, e, map_zero]
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, hcx x⟩
    · rintro ⟨b, hb⟩
      exact ⟨χ ⟨(a, b), hb⟩, h1 _⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, hcx x⟩
    · rintro ⟨a, ha⟩
      exact ⟨χ ⟨(a, b), ha⟩, h2 _⟩
  · intro b
    constructor
    · intro hb
      have hmem : α (0 : A) = β b := by rw [map_zero, hb]
      exact ⟨χ ⟨(0, b), hmem⟩, h1 _, h2 _⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hcx x, hx, map_zero]
  · intro a
    constructor
    · intro ha
      have hmem : α a = β (0 : B) := by rw [map_zero, ha]
      exact ⟨χ ⟨(a, 0), hmem⟩, h2 _, h1 _⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hcx x, hx, map_zero]
