import OMAStatements.S_mo_235592
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Module.LocalizedModule.Basic

open TensorProduct

namespace OMA.P_mo_235592

open OMA.S_mo_235592

theorem part1 (A : Type) [AddCommGroup A] (x : A) :
    (x ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ ∃ k : ℕ, 0 < k ∧ k • x = 0) := by
  have h1 : x ⊗ₜ[ℤ] (1 : ℚ) = 0 ↔ (TensorProduct.mk ℤ ℚ A 1) x = 0 := by
    rw [TensorProduct.mk_apply]
    constructor
    · intro h
      have := congrArg (TensorProduct.comm ℤ A ℚ) h
      simpa using this
    · intro h
      have := congrArg (TensorProduct.comm ℤ ℚ A) h
      simpa using this
  rw [h1, IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)]
  constructor
  · rintro ⟨⟨s, hs⟩, hsx⟩
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    rw [Submonoid.smul_def] at hsx
    simp only at hsx
    refine ⟨s.natAbs, Int.natAbs_pos.2 hs0, ?_⟩
    rcases Int.natAbs_eq s with h | h
    · rw [← natCast_zsmul, ← h, hsx]
    · rw [← natCast_zsmul]
      have : (s.natAbs : ℤ) = -s := by omega
      rw [this, neg_zsmul, hsx, neg_zero]
  · rintro ⟨k, hk, hkx⟩
    refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hk.ne')⟩, ?_⟩
    rw [Submonoid.smul_def]
    simp only
    rw [natCast_zsmul, hkx]

theorem part2 (K G V : Type) [Field K] [Group G] [AddCommGroup V] [Module K V]
    (k : ℕ) (hk : 0 < k) (ρ : G →* (V ≃ₗ[K] V)) :
    (∀ g : G, directSumRep k ρ g = LinearEquiv.refl K (Fin k → V)) ↔
      (∀ g : G, ρ g = LinearEquiv.refl K V) := by
  constructor
  · intro h g
    ext v
    have := congrArg (fun e : (Fin k → V) ≃ₗ[K] (Fin k → V) => e (fun _ => v) ⟨0, hk⟩) (h g)
    simpa [directSumRep] using this
  · intro h g
    ext v i
    change ρ g (v i) = v i
    rw [h g]
    rfl

end OMA.P_mo_235592

/-- A ⊗ ℚ is the localization of A at nonzero integers, so x ⊗ 1 = 0 iff some nonzero integer kills x; ρ^⊕k acts coordinatewise. -/
theorem OMA.solution : type_of% @OMA.S_mo_235592.main :=
  ⟨OMA.P_mo_235592.part1, fun K G V _ _ _ _ k hk ρ => OMA.P_mo_235592.part2 K G V k hk ρ⟩
