import OMAStatements.S_mo_430794
import Mathlib
open PrimeSpectrum
open scoped Pointwise

/-- Minimal primes of pB are exactly the primes over p (going down + incomparability for the integral extension B/A), which form one G-orbit; irreducible components of V(pB) correspond to minimal primes, and V(Q) ∩ V(R) = V(Q ⊔ R). -/
theorem OMA.solution : type_of% @OMA.S_mo_430794.main := by
  intro A B G _ _ _ _ _ _ _ _ _ _ _ p _ P _ _ I
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have horb : MulAction.orbit G P = p.primesOver B :=
    Algebra.IsInvariant.orbit_eq_primesOver A B G p P
  have hmin : I.minimalPrimes = MulAction.orbit G P := by
    rw [horb]
    ext Q
    constructor
    · rintro ⟨⟨hQ, hIQ⟩, hm⟩
      have hpq : p ≤ Q.under A := Ideal.map_le_iff_le_comap.mp hIQ
      have := hQ
      have : (Q.under A).IsPrime := Ideal.IsPrime.under A Q
      obtain ⟨Q', hQ'Q, hQ', hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A) Q hpq
      have hIQ' : I ≤ Q' := Ideal.map_le_iff_le_comap.mpr (le_of_eq hlo.over)
      have hEq : Q = Q' := le_antisymm (hm ⟨hQ', hIQ'⟩ hQ'Q) hQ'Q
      subst hEq
      exact ⟨hQ', hlo⟩
    · rintro ⟨hQ, hlo⟩
      refine ⟨⟨hQ, Ideal.map_le_iff_le_comap.mpr (le_of_eq hlo.over)⟩, fun Q'' hQ'' hle => ?_⟩
      obtain ⟨hQ''p, hIQ''⟩ := hQ''
      by_contra hne
      have hlt : Q'' < Q := lt_of_le_of_ne hle (fun h => hne (h ▸ le_rfl))
      have := hQ''p
      have hl := Ideal.IsIntegral.comap_lt_comap (R := A) hlt
      have h1 : p ≤ Q''.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.mp hIQ''
      have h2 : Q.comap (algebraMap A B) = p := hlo.over.symm
      rw [h2] at hl
      exact absurd hl (not_lt_of_ge h1)
  refine ⟨hmin, ?_, fun Q _ R _ => ⟨(zeroLocus_sup Q R).symm, ?_⟩⟩
  · rw [MulAction.index_stabilizer, ← hmin, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Ideal.minimalPrimes.equivIrreducibleComponents I).toEquiv).symm
  · rw [← zeroLocus_sup, zeroLocus_empty_iff_eq_top]
