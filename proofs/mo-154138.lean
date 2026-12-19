import OMAStatements.S_mo_154138
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.IntegralDomain
namespace OMA.P_mo_154138

lemma jac : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.mem_jacobson_bot] at hx
    rcases Int.isUnit_iff.mp (hx x) with h1 | h1
    · have : x * x = 0 := by linarith
      simpa [Ideal.mem_bot] using (mul_self_eq_zero.mp this)
    · nlinarith [mul_self_nonneg x]
  · have := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma finite_of_ft (F : Type) [Field F] [Algebra.FiniteType ℤ F] : Finite F := by
  have : IsJacobsonRing ℤ := jac
  have : Module.Finite ℤ F := finite_of_finite_type_of_isJacobsonRing ℤ F
  by_cases h : ringChar F = 0
  · exfalso
    have : CharP F 0 := h ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    have hinj : Function.Injective (algebraMap ℤ F) := Int.cast_injective
    have : Algebra.IsIntegral ℤ F := Algebra.IsIntegral.of_finite ℤ F
    exact Int.not_isField (isField_of_isIntegral_of_isField hinj (Field.toIsField F))
  · apply Module.finite_of_fg_torsion
    intro x
    refine ⟨⟨(ringChar F : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast h)⟩, ?_⟩
    show ((ringChar F : ℤ)) • x = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ringChar.Nat.cast_ringChar, zero_mul]

end OMA.P_mo_154138

/-- Zariski's lemma over the Jacobson ring ℤ makes a f.g. ℤ-field finite; finite domains are fields;
ℤ is a PID that is not a field. -/
theorem OMA.solution : type_of% @OMA.S_mo_154138.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R K _ _ _ _ _ _
    constructor
    · intro h0
      have hle : Ring.KrullDimLE 0 R := by
        rw [Ring.krullDimLE_iff]; exact h0.le
      have hF : IsField R := Ring.KrullDimLE.isField_of_isDomain
      let := hF.toField
      have : Finite R := OMA.P_mo_154138.finite_of_ft R
      exact Finite.of_surjective _ (IsLocalization.mk'_surjective (nonZeroDivisors R) (S := K))
    · intro hK
      have : Finite R := Finite.of_injective _ (IsFractionRing.injective R K)
      exact ringKrullDim_eq_zero_of_isField (Finite.isField_of_domain R)
  · intro K _ hK
    exact ⟨inferInstance, inferInstance, ringKrullDim_eq_zero_of_field K⟩
  · exact ⟨inferInstance, inferInstance, IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField⟩
