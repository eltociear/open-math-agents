import OMAStatements.S_mo_256361
namespace OMA.P_mo_256361
open Polynomial

theorem notdvd (R : Type) [CommRing R] [IsDomain R] :
    ¬ ((X : Polynomial (Polynomial R)) ∣ C X) := by
  intro h
  have := (Polynomial.X_dvd_iff).1 h
  simp at this

theorem key (R : Type) [CommRing R] [IsDomain R] (a b : Polynomial (Polynomial R))
    (h : C X * a = X * b) : ∃ t, a = X * t ∧ b = C X * t := by
  have hd : (X : Polynomial (Polynomial R)) ∣ C X * a := ⟨b, h⟩
  rcases (Polynomial.prime_X.dvd_or_dvd hd) with h1 | ⟨t, rfl⟩
  · exact absurd h1 (notdvd R)
  · refine ⟨t, rfl, ?_⟩
    have hX : (X : Polynomial (Polynomial R)) ≠ 0 := X_ne_zero
    apply mul_left_cancel₀ hX
    rw [← h]; ring

end OMA.P_mo_256361

open Polynomial

/-- X is prime in R[X][X] and does not divide C X, giving Koszul exactness; diag splits by constants. -/
theorem OMA.solution : type_of% @OMA.S_mo_256361.main := by
  intro R _ _
  have hu : (OMA.S_mo_256361.u : OMA.S_mo_256361.S R) = C X := rfl
  have hv : (OMA.S_mo_256361.v : OMA.S_mo_256361.S R) = X := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨C (C r), by simp [OMA.S_mo_256361.diag]⟩
  · intro f
    constructor
    · intro hf
      -- f = C (f.coeff 0) + X * q, and f.coeff 0 = C 0 + X * q'
      obtain ⟨q, hq⟩ : (X : OMA.S_mo_256361.S R) ∣ f - C (f.coeff 0) := by
        rw [Polynomial.X_dvd_iff]; simp
      obtain ⟨q', hq'⟩ : (X : Polynomial R) ∣ f.coeff 0 := by
        rw [Polynomial.X_dvd_iff]; exact hf
      refine ⟨C q', q, ?_⟩
      rw [hu, hv]
      have : f = C (f.coeff 0) + X * q := by rw [← hq]; ring
      rw [this, hq', C_mul]
    · rintro ⟨a, b, rfl⟩
      simp [OMA.S_mo_256361.diag, hu, hv, mul_comm]
  · intro a b
    rw [hu, hv]
    constructor
    · intro h
      obtain ⟨t, ha, hb⟩ := OMA.P_mo_256361.key R a (-b) (by linear_combination h)
      exact ⟨-t, by rw [ha]; ring, by linear_combination -hb⟩
    · rintro ⟨t, rfl, rfl⟩; ring
  · intro t s h
    simp only [Prod.mk.injEq, hv] at h
    have hX : (X : OMA.S_mo_256361.S R) ≠ 0 := X_ne_zero
    exact mul_left_cancel₀ (neg_ne_zero.mpr hX) h.1
  · intro a b
    rw [hu, hv]
    constructor
    · intro h
      obtain ⟨t, hb, ha⟩ := OMA.P_mo_256361.key R b a (by linear_combination h)
      exact ⟨t, ha, hb⟩
    · rintro ⟨t, rfl, rfl⟩; ring
  · rintro ⟨e⟩
    have hsub : ∀ x y : {t : OMA.S_mo_256361.S R // OMA.S_mo_256361.u * t = 0 ∧
        OMA.S_mo_256361.v * t = 0}, x = y := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hX : (X : OMA.S_mo_256361.S R) ≠ 0 := X_ne_zero
      rw [hv] at hx hy
      have : x = 0 := (mul_eq_zero.1 hx.2).resolve_left hX
      have : y = 0 := (mul_eq_zero.1 hy.2).resolve_left hX
      subst_vars; rfl
    exact zero_ne_one (e.injective (hsub _ _))
