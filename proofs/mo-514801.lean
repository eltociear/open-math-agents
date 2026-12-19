import OMAStatements.S_mo_514801
import Mathlib
/-- Explicit lattice-point checks: cone decompositions, determinants, support functions max/sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  open OMA.S_mo_514801 in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨p1, p2⟩
    exact ⟨e, f, ⟨rfl, rfl⟩, p1, p2, by simp [e, f], by simp [e, f]⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · refine ⟨fun p => p.1 + p.2, ?_⟩
    rintro a b ⟨rfl, rfl⟩
    refine ⟨1, 1, fun p => ⟨by simp, ?_⟩⟩
    constructor
    · intro _
      exact ⟨p.1, p.2, by simp [e, f], by simp [e, f]⟩
    · intro _
      simp
  · rintro p ⟨q, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩ <;> simp [boundary]
  · rintro ⟨p1, p2⟩
    rcases le_total p2 p1 with h | h
    · refine ⟨e, d, Or.inl ⟨rfl, rfl⟩, p1 - p2, p2, ?_, ?_⟩ <;> simp [e, d] <;> omega
    · refine ⟨d, f, Or.inr ⟨rfl, rfl⟩, p1, p2 - p1, ?_, ?_⟩ <;> simp [d, f] <;> omega
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · refine ⟨fun p => max p.1 p.2, ?_⟩
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨1, 0, fun p => ⟨by simp, ?_⟩⟩
      simp only [inside, e, d]
      constructor
      · intro h
        exact ⟨p.1 - p.2, p.2, by omega, by omega⟩
      · rintro ⟨i, j, h1, h2⟩
        omega
    · refine ⟨0, 1, fun p => ⟨by simp, ?_⟩⟩
      simp only [inside, d, f]
      constructor
      · intro h
        exact ⟨p.1, p.2 - p.1, by omega, by omega⟩
      · rintro ⟨i, j, h1, h2⟩
        omega
  · intro p hp
    simp [boundary, hp]
  · rintro p ⟨i, j, h1, h2⟩ ⟨k, l, h3, h4⟩
    simp [e, d, f] at *
    omega
  · exact ⟨e, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  · rintro ⟨q, h | h⟩ <;> simp [original, d, e, f] at h
