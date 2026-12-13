import OMAStatements.S_mo_333528
import Mathlib

namespace OMA.P_mo_333528
open OMA.S_mo_333528 Polynomial

noncomputable def lin : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun p := fun x => p.eval x
  map_add' p q := by
    funext x
    simp
  map_smul' c p := by
    funext x
    simp

lemma lin_mem (p : ℝ[X]) : lin p ∈ C1 := by
  show ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => p.eval x)
  have h := Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) p (⊤ : ℕ∞)
  simpa using h

noncomputable def φ : ℝ[X] →ₗ[ℝ] (C1 ⧸ LinearMap.range d0) :=
  (LinearMap.range d0).mkQ ∘ₗ (LinearMap.codRestrict C1 lin lin_mem)

lemma poly_zero (p : ℝ[X]) (h : derivative p = p) : p = 0 := by
  by_cases hd : p.natDegree = 0
  · have hc := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [hc, Polynomial.derivative_C] at h
    rw [hc]
    exact h.symm
  · have hlt := Polynomial.natDegree_derivative_lt hd
    rw [h] at hlt
    exact absurd hlt (lt_irrefl _)

lemma φ_inj : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hmem : LinearMap.codRestrict C1 lin lin_mem p ∈ LinearMap.range d0 := by
    rw [← Submodule.Quotient.mk_eq_zero]
    exact hp
  obtain ⟨f, hf⟩ := hmem
  have h1 : deriv (f.1 : ℝ → ℝ) = fun x => p.eval x := congrArg Subtype.val hf
  have h2 : deriv (f.1 : ℝ → ℝ) = f.1 := f.2.2
  have h3 : deriv (fun x : ℝ => p.eval x) = fun x => p.eval x := by
    rw [h2] at h1
    rw [← h1]
    exact h2
  apply poly_zero
  apply Polynomial.funext
  intro x
  have h4 := congrFun h3 x
  rw [Polynomial.deriv] at h4
  exact h4

end OMA.P_mo_333528

open OMA.P_mo_333528 in
/-- Disproof: a polynomial function equal to the derivative of an f with f' = f satisfies p' = p and hence vanishes, so polynomials inject into the quotient, which is therefore infinite-dimensional. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333528.main) := by
  intro h
  have hfin : FiniteDimensional ℝ (Polynomial ℝ) :=
    @FiniteDimensional.of_injective _ _ _ _ _ _ _ _ φ φ_inj h
  exact Polynomial.not_finite hfin
