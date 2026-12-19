import OMAStatements.S_mo_295657
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.Nilpotent

namespace OMA.P_mo_295657
open LaurentPolynomial

theorem cL_zero {B : Type} [CommRing B] (p : Polynomial B) :
    (Polynomial.toLaurent p).coeff (0 : ℤ) = p.coeff 0 := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ 0

theorem frame_iff (B : Type) [CommRing B] (u : B) :
    OMA.S_mo_295657.HasFrame u ↔ u ^ 2 = 1 := by
  constructor
  · rintro ⟨f, g, -, hg, heq, h0⟩
    have hc : f.coeff 0 = g.coeff 0 := by
      have := congrArg (fun F : B[T;T⁻¹] => F.coeff (0 : ℤ)) heq
      simpa only [invert_apply, neg_zero, cL_zero] using this
    have hu : IsUnit (g.coeff 0) := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent.mp hg).1
    exact hu.mul_right_cancel (by rw [one_mul, ← h0, hc])
  · intro h
    exact ⟨1, 1, isUnit_one, isUnit_one, by simp, by simp [h]⟩

end OMA.P_mo_295657

open LaurentPolynomial in
/-- Comparing constant terms of f = invert g shows f(0) = g(0) is a unit, so a frame exists iff u² = 1;
in characteristic two t² - 1 = (t - 1)², and t - 1 is a nonzero nonunit (evaluate at t = 1). -/
theorem OMA.solution : type_of% @OMA.S_mo_295657.main := by
  refine ⟨OMA.P_mo_295657.frame_iff, ?_⟩
  intro K _ h2 A t I
  have h2A : (1 : K[T;T⁻¹]) + 1 = 0 := by
    have := congrArg (algebraMap K K[T;T⁻¹]) h2
    simpa using this
  have hsq : ((T 1 : K[T;T⁻¹]) - 1) ^ 2 = (T 1) ^ 2 - 1 := by
    linear_combination (1 - (T 1 : K[T;T⁻¹])) * h2A
  have hne : (T 1 : K[T;T⁻¹]) - 1 ≠ 0 := by
    intro h
    have := congrArg (fun F : K[T;T⁻¹] => F.coeff (1 : ℤ)) (sub_eq_zero.mp h)
    simp only [← T_zero, T_apply] at this
    simp at this
  refine ⟨inferInstance, isUnit_T 1, fun J => ?_, ?_, ?_⟩
  · rw [OMA.P_mo_295657.frame_iff]
    show _ ↔ Ideal.span {((T 1 : K[T;T⁻¹]) - 1) ^ 2} ≤ J
    rw [Ideal.span_singleton_le_iff_mem, hsq, ← sub_eq_zero, ← map_pow, ← map_one (Ideal.Quotient.mk J),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  · show Ideal.Quotient.mk (Ideal.span {((T 1 : K[T;T⁻¹]) - 1) ^ 2}) ((T 1 : K[T;T⁻¹]) - 1) ≠ 0
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨r, hr⟩
    have h1 : (1 : K[T;T⁻¹]) = ((T 1 : K[T;T⁻¹]) - 1) * r := by
      apply mul_left_cancel₀ hne
      linear_combination hr
    have := congrArg (eval₂ (RingHom.id K) 1) h1
    simp [eval₂_T] at this
  · show (Ideal.Quotient.mk (Ideal.span {((T 1 : K[T;T⁻¹]) - 1) ^ 2}) ((T 1 : K[T;T⁻¹]) - 1)) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
