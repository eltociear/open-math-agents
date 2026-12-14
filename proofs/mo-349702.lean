import OMAStatements.S_mo_349702
import Mathlib

/-- Clopen subsets of the spectrum are exactly basic opens of idempotents, and basicOpen is injective on idempotents, so connectedness is the same as having only the trivial idempotents. -/
theorem OMA.solution : type_of% @OMA.S_mo_349702.main := by
  intro R _
  rw [connectedSpace_iff_clopen]
  constructor
  · rintro ⟨hne, h⟩
    have hnt : Nontrivial R := by
      by_contra hc
      rw [not_nontrivial_iff_subsingleton] at hc
      obtain ⟨p⟩ := hne
      exact p.2.ne_top (Subsingleton.elim _ _)
    refine ⟨hnt, fun e he => ?_⟩
    have hid : IsIdempotentElem e := he
    rcases h (PrimeSpectrum.basicOpen e) (PrimeSpectrum.isClopen_iff.2 ⟨e, hid, rfl⟩) with h0 | h1
    · left
      have : (PrimeSpectrum.basicOpen e) = PrimeSpectrum.basicOpen (0 : R) := by
        apply SetLike.coe_injective
        rw [h0]; simp
      exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem hid IsIdempotentElem.zero this
    · right
      have : (PrimeSpectrum.basicOpen e) = PrimeSpectrum.basicOpen (1 : R) := by
        apply SetLike.coe_injective
        rw [h1]; simp
      exact PrimeSpectrum.basicOpen_injOn_isIdempotentElem hid IsIdempotentElem.one this
  · rintro ⟨hnt, h⟩
    refine ⟨inferInstance, fun s hs => ?_⟩
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rcases h e he with rfl | rfl
    · left; simp
    · right; simp
