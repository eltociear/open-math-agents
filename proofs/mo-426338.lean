import OMAStatements.S_mo_426338
import Mathlib

namespace OMA.P_mo_426338
open OMA.S_mo_426338

theorem prime_of (p : Nat) (h : IsPrimeNat p) : p.Prime := Nat.prime_def.mpr h

theorem natAbs_one_of_dvd_pow {p : Nat} (hp : p.Prime) {x : Int} {k : Nat}
    (hx : x ∣ (p : Int) ^ k) (hn : ¬ (p : Int) ∣ x) : x.natAbs = 1 := by
  have h1 : x.natAbs ∣ p ^ k := by
    have := Int.natAbs_dvd_natAbs.mpr hx
    simpa [Int.natAbs_pow] using this
  have h2 : Nat.Coprime x.natAbs p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    apply hn
    exact Int.natCast_dvd.mpr h
  exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right k h2) h1

theorem odd_coprime8 (n : Nat) (hn : Odd n) : Int.gcd 8 (n : Int) = 1 := by
  have h2 : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hn
  have : Nat.Coprime 8 n := by
    have := Nat.Coprime.pow_left 3 h2
    simpa using this
  simpa [Int.gcd] using this

theorem jac_u (p : Nat) [Fact p.Prime] (u : Int) (hu : u % 4 = 1) (hp : (p : Int) = u * u + 64) :
    jacobiSym u p = 1 := by
  have hp4 : p % 4 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, u = 4 * m + 1 := ⟨u / 4, by omega⟩
    have : (p : Int) = 4 * (4 * m * m + 2 * m + 16) + 1 := by rw [hp, hm]; ring
    omega
  set n := u.natAbs with hn
  have hnodd : Odd n := by
    rw [hn, Int.natAbs_odd]
    exact Int.odd_iff.mpr (by omega)
  have hpn : (p : Int) = (n : Int) * n + 64 := by
    rw [hp, hn, ← Int.natAbs_mul_self' u]
  have hJn : jacobiSym (n : Int) p = 1 := by
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hnodd]
    rw [jacobiSym.mod_left' (a₂ := (8 : Int) ^ 2)]
    · exact jacobiSym.sq_one' (odd_coprime8 n hnodd)
    · rw [hpn]
      have : (n : Int) * n + 64 = 64 + n * n := by ring
      rw [this, Int.add_mul_emod_self_right]
      norm_num
  rcases Int.natAbs_eq u with h | h
  · rw [h, ← hn]; exact hJn
  · rw [h, ← hn, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_one_mod_four hp4, hJn]
    rfl

end OMA.P_mo_426338

open OMA.S_mo_426338 OMA.P_mo_426338 in
/-- Explicit invariant computations; split reduction via quadratic reciprocity (Setzer-Neumann),
explicit square roots 3a1 - 9a3 or a1^5 (Tate normal form), and finite checks for 17a1/11a1/37a1. -/
theorem OMA.solution : type_of% @OMA.S_mo_426338.main := by
  have parity : ∀ rank : Nat, SatisfiesParity (primeConductorRootNumber true) rank →
      rank % 2 = 0 ∧ rank ≠ 1 := by
    intro rank h
    by_cases hr : rank % 2 = 0
    · exact ⟨hr, by omega⟩
    · exfalso
      simp [SatisfiesParity, primeConductorRootNumber, hr] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u p hu hprime hp
    have hpr := prime_of p hprime
    have := Fact.mk hpr
    obtain ⟨k, rfl⟩ : ∃ k, u = 4 * k + 1 := ⟨u / 4, by omega⟩
    have hk : (4 * k + 1 - 1) / 4 = k := by omega
    have hdisc : (setzerNeumann (4 * k + 1)).discriminant = (p : Int) := by
      simp only [WeierstrassCurve.discriminant, WeierstrassCurve.b2, WeierstrassCurve.b4,
        WeierstrassCurve.b6, WeierstrassCurve.b8, setzerNeumann, hk, hp]
      ring
    have hc4 : (setzerNeumann (4 * k + 1)).c4 = (4 * k + 1) * (4 * k + 1) + 48 := by
      simp only [WeierstrassCurve.c4, WeierstrassCurve.b2, WeierstrassCurve.b4, setzerNeumann, hk]
      ring
    have hc6 : (setzerNeumann (4 * k + 1)).c6 =
        -((4 * k + 1) * (4 * k + 1) * (4 * k + 1)) - 72 * (4 * k + 1) := by
      simp only [WeierstrassCurve.c6, WeierstrassCurve.b2, WeierstrassCurve.b4,
        WeierstrassCurve.b6, setzerNeumann, hk]
      ring
    refine ⟨hdisc, ⟨⟨hdisc ▸ dvd_refl _, ?_⟩, ?_⟩, parity⟩
    · rw [hc4]
      intro h
      have h16 : (p : Int) ∣ 16 := by
        have : (16 : Int) = p - ((4 * k + 1) * (4 * k + 1) + 48) := by rw [hp]; ring
        rw [this]; exact dvd_sub (dvd_refl _) h
      have := Int.le_of_dvd (by norm_num) h16
      nlinarith
    · -- J(-2u | p) = 1
      have hp8 : p % 8 = 1 := by
        have : (p : Int) = 8 * (2 * k * k + k + 8) + 1 := by rw [hp]; ring
        omega
      have hJ2 : jacobiSym (-2) p = 1 := by
        rw [jacobiSym.at_neg_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈'_nat_eq_if_mod_eight]
        simp [hp8]
        omega
      have hJ : jacobiSym (-2 * (4 * k + 1)) p = 1 := by
        rw [jacobiSym.mul_left, hJ2, jac_u p (4 * k + 1) (by omega) hp, one_mul]
      have hL : legendreSym p (-2 * (4 * k + 1)) = 1 := by
        rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
      have hne : (((-2 * (4 * k + 1) : Int)) : ZMod p) ≠ 0 := by
        intro h0
        rw [← legendreSym.eq_zero_iff] at h0
        rw [h0] at hL; norm_num at hL
      obtain ⟨x, hx⟩ := (legendreSym.eq_one_iff p hne).mp hL
      refine ⟨8 * (x.val : Int), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hc4, hc6]
      have hpz : ((4 * (k : ZMod p) + 1)) ^ 2 + 64 = 0 := by
        have := congrArg (fun z : Int => (z : ZMod p)) hp
        simp only [Int.cast_natCast, ZMod.natCast_self] at this
        push_cast at this
        linear_combination -this
      push_cast at hx ⊢
      rw [ZMod.natCast_zmod_val]
      linear_combination (-64 : ZMod p) * hx +
        (-(4 * (k : ZMod p) + 1) ^ 3 - 56 * (4 * (k : ZMod p) + 1)) * hpz
  · intro p a1 a3 k hprime hp5 hk hmult hdisc
    have hpr := prime_of p hprime
    refine ⟨⟨hmult, ?_⟩, parity⟩
    have hD : (tateThreeTorsion a1 a3).discriminant = a3 ^ 3 * (a1 ^ 3 - 27 * a3) := by
      simp only [WeierstrassCurve.discriminant, WeierstrassCurve.b2, WeierstrassCurve.b4,
        WeierstrassCurve.b6, WeierstrassCurve.b8, tateThreeTorsion]
      ring
    have hcc : (tateThreeTorsion a1 a3).c4 * (tateThreeTorsion a1 a3).c6 =
        (a1 ^ 4 - 24 * a1 * a3) * (-a1 ^ 6 + 36 * a1 ^ 3 * a3 - 216 * a3 ^ 2) := by
      simp only [WeierstrassCurve.c4, WeierstrassCurve.c6, WeierstrassCurve.b2, WeierstrassCurve.b4,
        WeierstrassCurve.b6, tateThreeTorsion]
      ring
    rw [hcc]
    have hpp : Prime (p : Int) := Nat.prime_iff_prime_int.mp hpr
    by_cases h3 : (p : Int) ∣ a3
    · refine ⟨a1 ^ 5, ?_⟩
      have : a1 ^ 5 * a1 ^ 5 + (a1 ^ 4 - 24 * a1 * a3) * (-a1 ^ 6 + 36 * a1 ^ 3 * a3 - 216 * a3 ^ 2)
          = a3 * (60 * a1 ^ 7 - 1080 * a1 ^ 4 * a3 + 5184 * a1 * a3 ^ 2) := by ring
      rw [this]; exact Dvd.dvd.mul_right h3 _
    · -- a3 = ±1
      have hdvd : a3 ∣ (p : Int) ^ k := by
        rcases hdisc with h | h
        · rw [← h, hD]; exact Dvd.intro (a3 ^ 2 * (a1 ^ 3 - 27 * a3)) (by ring)
        · rw [← dvd_neg, ← h, hD]; exact Dvd.intro (a3 ^ 2 * (a1 ^ 3 - 27 * a3)) (by ring)
      have ha3 := natAbs_one_of_dvd_pow hpr hdvd h3
      rcases Int.natAbs_eq_iff.mp ha3 with hs | hs <;> simp only [Nat.cast_one] at hs <;> subst hs
      · refine ⟨3 * a1 - 9, ?_⟩
        have hq : ¬ (p : Int) ∣ (a1 ^ 2 + 3 * a1 + 9) → False := by
          intro hn
          have hd2 : (a1 ^ 2 + 3 * a1 + 9) ∣ (p : Int) ^ k := by
            rcases hdisc with h | h
            · rw [← h, hD]; exact Dvd.intro (a1 - 3) (by ring)
            · rw [← dvd_neg, ← h, hD]; exact Dvd.intro (a1 - 3) (by ring)
          have := natAbs_one_of_dvd_pow hpr hd2 hn
          have h0 : 0 ≤ a1 ^ 2 + 3 * a1 + 9 := by nlinarith
          have : a1 ^ 2 + 3 * a1 + 9 = 1 := by omega
          nlinarith
        have hq' : (p : Int) ∣ (a1 ^ 2 + 3 * a1 + 9) := by by_contra hn; exact hq hn
        have : (3 * a1 - 9) * (3 * a1 - 9) + (a1 ^ 4 - 24 * a1 * 1) *
            (-a1 ^ 6 + 36 * a1 ^ 3 * 1 - 216 * 1 ^ 2) = (a1 ^ 2 + 3 * a1 + 9) *
            (-a1 ^ 8 + 3 * a1 ^ 7 + 33 * a1 ^ 5 - 99 * a1 ^ 4 - 189 * a1 ^ 2 + 567 * a1 + 9) := by
          ring
        rw [this]; exact Dvd.dvd.mul_right hq' _
      · refine ⟨3 * a1 + 9, ?_⟩
        have hq : ¬ (p : Int) ∣ (a1 ^ 2 - 3 * a1 + 9) → False := by
          intro hn
          have hd2 : (a1 ^ 2 - 3 * a1 + 9) ∣ (p : Int) ^ k := by
            rcases hdisc with h | h
            · rw [← h, hD]; exact Dvd.intro (-(a1 + 3)) (by ring)
            · rw [← dvd_neg, ← h, hD]; exact Dvd.intro (-(a1 + 3)) (by ring)
          have := natAbs_one_of_dvd_pow hpr hd2 hn
          have h0 : 0 ≤ a1 ^ 2 - 3 * a1 + 9 := by nlinarith
          have : a1 ^ 2 - 3 * a1 + 9 = 1 := by omega
          nlinarith
        have hq' : (p : Int) ∣ (a1 ^ 2 - 3 * a1 + 9) := by by_contra hn; exact hq hn
        have : (3 * a1 + 9) * (3 * a1 + 9) + (a1 ^ 4 - 24 * a1 * -1) *
            (-a1 ^ 6 + 36 * a1 ^ 3 * -1 - 216 * (-1) ^ 2) = (a1 ^ 2 - 3 * a1 + 9) *
            (-a1 ^ 8 - 3 * a1 ^ 7 - 33 * a1 ^ 5 - 99 * a1 ^ 4 - 189 * a1 ^ 2 - 567 * a1 + 9) := by
          ring
        rw [this]; exact Dvd.dvd.mul_right hq' _
  · refine ⟨by decide, ⟨⟨by decide, by decide⟩, 8, by decide⟩, by decide,
      ⟨⟨by decide, by decide⟩, 1, by decide⟩⟩
  · refine ⟨by decide, ⟨⟨by decide, by decide⟩, ?_⟩,
      by unfold SatisfiesParity primeConductorRootNumber; decide⟩
    intro r h
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 37).mpr h
    have key : ∀ x : ZMod 37, x * x + ((curve37a1.c4 * curve37a1.c6 : Int) : ZMod 37) ≠ 0 := by
      decide
    push_cast at h0
    exact key (r : ZMod 37) (by push_cast; exact h0)
