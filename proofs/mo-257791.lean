import OMAStatements.S_mo_257791
import Mathlib

namespace OMA.P_mo_257791
open TensorProduct

theorem lmul_bij : Function.Bijective (Algebra.TensorProduct.lmul' ℤ (S := ℚ)) := by
  have hcomp : ∀ z : ℚ ⊗[ℤ] ℚ, Algebra.TensorProduct.lmul' ℤ (S := ℚ) z
      = TensorProduct.lift (LinearMap.mul ℤ ℚ) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  constructor
  · intro x y h
    apply Algebra.IsEpi.injective_lift_mul (R := ℤ) (A := ℚ)
    rw [← hcomp, ← hcomp]
    exact h
  · intro q
    exact ⟨q ⊗ₜ[ℤ] 1, by simp⟩

theorem not_fin : ¬ Module.Finite ℤ ℚ := by
  intro h
  have hs := (Algebra.isEpi_iff_surjective_algebraMap_of_finite (R := ℤ) (A := ℚ)).mp inferInstance
  obtain ⟨n, hn⟩ := hs (1 / 2)
  have hn' : (n : ℚ) = 1 / 2 := by simpa using hn
  have h1 : (2 : ℚ) * (n : ℚ) = 1 := by rw [hn']; norm_num
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h1
  omega

theorem loc_iso (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (P : Ideal K) [P.IsPrime] :
    Nonempty (Localization.AtPrime (P.comap (algebraMap R K)) ≃ₐ[R] Localization.AtPrime P) := by
  obtain rfl : P = ⊥ := (Ideal.eq_bot_or_top P).resolve_right (Ideal.IsPrime.ne_top inferInstance)
  have hM : ((⊥ : Ideal K).comap (algebraMap R K)).primeCompl = nonZeroDivisors R := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    exact not_congr (IsFractionRing.to_map_eq_zero_iff)
  have i1 : IsLocalization ((⊥ : Ideal K).comap (algebraMap R K)).primeCompl K := by
    rw [hM]
    infer_instance
  let e1 : Localization.AtPrime ((⊥ : Ideal K).comap (algebraMap R K)) ≃ₐ[R] K :=
    IsLocalization.algEquiv ((⊥ : Ideal K).comap (algebraMap R K)).primeCompl _ K
  have hU : (⊥ : Ideal K).primeCompl ≤ IsUnit.submonoid K := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx (Ideal.zero_mem _)
    exact hx0.isUnit
  let e2 : K ≃ₐ[K] Localization.AtPrime (⊥ : Ideal K) :=
    IsLocalization.atUnits K (⊥ : Ideal K).primeCompl hU
  exact ⟨e1.trans (e2.restrictScalars R)⟩

end OMA.P_mo_257791

/-- Counterexample Z → Q: the multiplication map Q ⊗ Q → Q is bijective since Q is an epimorphic Z-algebra, the only prime of Q is 0 where both local rings are Q, yet Q is not a finite Z-module. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257791.main) := by
  intro h
  exact OMA.P_mo_257791.not_fin (h ℤ ℚ OMA.P_mo_257791.lmul_bij
    (fun P _ => OMA.P_mo_257791.loc_iso ℤ ℚ P))
