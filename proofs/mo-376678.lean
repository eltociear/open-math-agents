import OMAStatements.S_mo_376678
import Mathlib

namespace OMA.P_mo_376678

theorem xn {A : Type} [CommRing A] (D : A → A) (δ : MvPolynomial ℕ A → MvPolynomial ℕ A)
    (hδ : ∀ i : ℕ, δ (MvPolynomial.X i) = MvPolynomial.X (i + 1))
    (S : MvPolynomial ℕ A →+* A)
    (hD : ∀ p : MvPolynomial ℕ A, S (δ p) = D (S p)) (n : ℕ) :
    S (MvPolynomial.X n) = D^[n] (S (MvPolynomial.X 0)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← hδ, hD, ih, Function.iterate_succ_apply']

theorem ev {A : Type} [CommRing A] (D : A → A) (δ : MvPolynomial ℕ A → MvPolynomial ℕ A)
    (hδ : ∀ i : ℕ, δ (MvPolynomial.X i) = MvPolynomial.X (i + 1))
    (S : MvPolynomial ℕ A →+* A) (hC : ∀ a : A, S (MvPolynomial.C a) = a)
    (hD : ∀ p : MvPolynomial ℕ A, S (δ p) = D (S p)) (p : MvPolynomial ℕ A) :
    S p = MvPolynomial.eval₂ (RingHom.id A) (fun n => D^[n] (S (MvPolynomial.X 0))) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [hC, MvPolynomial.eval₂_C]; rfl
  | add p q hp hq => rw [map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p n hp => rw [map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, xn D δ hδ S hD n]

end OMA.P_mo_376678

/-- Induction on n gives S(X n) = D^[n](S(X 0)); polynomial induction then identifies S with eval₂, giving uniqueness; iterating S∘δ = D∘S with D 0 = 0 gives the last part. -/
theorem OMA.solution : type_of% @OMA.S_mo_376678.main := by
  intro A _ D δ hδ
  refine ⟨?_, ?_, ?_⟩
  · intro S hC hD
    exact ⟨OMA.P_mo_376678.xn D δ hδ S hD, OMA.P_mo_376678.ev D δ hδ S hC hD⟩
  · intro S₁ S₂ hC₁ hD₁ hC₂ hD₂ h0
    apply RingHom.ext
    intro p
    rw [OMA.P_mo_376678.ev D δ hδ S₁ hC₁ hD₁ p, OMA.P_mo_376678.ev D δ hδ S₂ hC₂ hD₂ p, h0]
  · intro hD0 S P hD hP k
    induction k with
    | zero => exact hP
    | succ k ih => rw [Function.iterate_succ_apply', hD, ih, hD0]
