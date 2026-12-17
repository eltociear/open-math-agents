import OMAStatements.S_mo_247014
import Mathlib

namespace OMA.P_mo_247014
open OMA.S_mo_247014

theorem uniq (p n k₁ k₂ : Nat) (hp : IsPrimeNat p) (h1 : PadicVal p n k₁) (h2 : PadicVal p n k₂) :
    k₁ = k₂ := by
  obtain ⟨m1, e1, d1⟩ := h1
  obtain ⟨m2, e2, d2⟩ := h2
  have hp0 : 0 < p := by have := hp.1; omega
  rcases lt_trichotomy k₁ k₂ with h | h | h
  · exfalso; apply d1
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : p ^ k₁ * m1 = p ^ k₁ * (p ^ (c + 1) * m2) := by rw [← e1, e2]; ring
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    rw [this]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  · exact h
  · exfalso; apply d2
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h
    have : p ^ k₂ * m2 = p ^ k₂ * (p ^ (c + 1) * m1) := by rw [← e2, e1]; ring
    have := Nat.eq_of_mul_eq_mul_left (by positivity) this
    rw [this]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _

theorem mulv (p a b k₁ k₂ : Nat) (hp : IsPrimeNat p) (h1 : PadicVal p a k₁) (h2 : PadicVal p b k₂) :
    PadicVal p (a * b) (k₁ + k₂) := by
  obtain ⟨m1, e1, d1⟩ := h1
  obtain ⟨m2, e2, d2⟩ := h2
  refine ⟨m1 * m2, by rw [e1, e2, pow_add]; ring, fun h => ?_⟩
  rcases hp.2 _ _ h with h | h
  · exact d1 h
  · exact d2 h

theorem powv (p k : Nat) (hp : IsPrimeNat p) : PadicVal p (p ^ k) k :=
  ⟨1, by ring, fun h => by have := Nat.le_of_dvd one_pos h; have := hp.1; omega⟩

theorem onev (p : Nat) (hp : IsPrimeNat p) : PadicVal p 1 0 := by
  simpa using powv p 0 hp

theorem disc (p : Nat) (X : EllipticSSK3 p) :
    X.torsOrder * X.torsOrder * p ^ (2 * X.sigma) * X.regDen =
      listProd X.fiberDiscs * X.regNum := by
  rw [X.index_disc_formula, mul_assoc, X.orth_height_formula]; ring

theorem part4 (p : Nat) (hp : IsPrimeNat p) (X : EllipticSSK3 p) (vT vTors vNum vDen : Nat)
    (hT : PadicVal p (listProd X.fiberDiscs) vT) (hTo : PadicVal p X.torsOrder vTors)
    (hN : PadicVal p X.regNum vNum) (hD : PadicVal p X.regDen vDen) :
    2 * X.sigma + 2 * vTors + vDen = vT + vNum := by
  have hL := mulv _ _ _ _ _ hp (mulv _ _ _ _ _ hp (mulv _ _ _ _ _ hp hTo hTo) (powv p (2 * X.sigma) hp)) hD
  have hR := mulv _ _ _ _ _ hp hT hN
  rw [disc] at hL
  have := uniq _ _ _ _ hp hL hR
  omega

end OMA.P_mo_247014

open OMA.S_mo_247014 OMA.P_mo_247014 in
/-- p-adic valuation is unique and additive for primes; apply it to the Shioda-Tate discriminant identity; explicit witnesses for the examples. -/
theorem OMA.solution : type_of% @OMA.S_mo_247014.main := by
  refine ⟨fun p n k₁ k₂ hp h1 h2 => uniq p n k₁ k₂ hp h1 h2,
    fun p a b k₁ k₂ hp h1 h2 => mulv p a b k₁ k₂ hp h1 h2,
    fun p X => ⟨by have := X.shioda_tate_rank; omega, disc p X⟩, ?_, ?_, ?_⟩
  · intro p hp X vT vTors vNum vDen hT hTo hN hD
    have := part4 p hp X vT vTors vNum vDen hT hTo hN hD
    exact ⟨this, by omega⟩
  · intro p hp X vT vTors h1 h2 hT hTo
    have := part4 p hp X vT vTors 0 0 hT hTo (h1 ▸ onev p hp) (h2 ▸ onev p hp)
    omega
  · refine ⟨⟨1, by norm_num, [16, 4], [4, 4], 0, 2, 4, 1, 1, by decide, by decide, by decide⟩,
      ⟨1, by norm_num, [6, 6, 6], [3, 3, 3], 2, 3, 3, 3, 1, by decide, by decide, by decide⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
