import OMAStatements.S_mo_112685
import Mathlib

namespace OMA.P_mo_112685
open OMA.S_mo_112685

lemma norm4 {D : ℤ} (α : QuadInt D) : 4 * quadNorm α = α.x * α.x - D * α.y * α.y := by
  unfold quadNorm; exact Int.mul_ediv_cancel' α.norm_int

lemma dvd2 (p N : ℤ) : p ∣ 2 * p + N ↔ p ∣ N := dvd_add_right (dvd_mul_left p 2)

lemma dvdN {p : ℕ} {D : ℤ} (α : QuadInt D) (h : (p : ℤ) ∣ quadNorm α) :
    (p : ℤ) ∣ α.x * α.x - D * α.y * α.y := by
  rw [← norm4]; exact dvd_mul_of_dvd_right h 4

lemma lemA {p : ℕ} (hp : Nat.Prime p) (D x y : ℤ) (h : (p : ℤ) ∣ x * x - D * y * y)
    (hy : ¬ (p : ℤ) ∣ y) : ∃ r : ℤ, (p : ℤ) ∣ r * r - D ∧ ((p : ℤ) ∣ r → (p : ℤ) ∣ x) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hy' : (y : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h' : ((x * x - D * y * y : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  push_cast at h'
  refine ⟨(((x : ZMod p) / (y : ZMod p)).val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    linear_combination h'
  · intro hr
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr ⊢
    push_cast at hr
    rw [ZMod.natCast_zmod_val] at hr
    rcases div_eq_zero_iff.mp hr with h1 | h1
    · exact h1
    · exact absurd h1 hy'

lemma lemB {p : ℕ} (x : ℤ) (hx : (p : ℤ) ∣ x) (hb : x * x ≤ 16 * (p : ℤ)) (hp : 16 < p) :
    x = 0 := by
  obtain ⟨k, rfl⟩ := hx
  by_contra hk
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : 0 < k * k := mul_self_pos.mpr hk0
  have hp' : (16 : ℤ) < p := by exact_mod_cast hp
  have e : (p:ℤ) * k * (p * k) = p * p * (k * k) := by ring
  have h2 : (p:ℤ) * p * 1 ≤ p * p * (k * k) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
  nlinarith

end OMA.P_mo_112685

open OMA.S_mo_112685 OMA.P_mo_112685 in
/-- Elementary: expand the quartic using 4N = x²-Dy², reduce mod p (ZMod p for square roots of D),
and use |x| ≥ p > 16 for nonzero multiples of p against the Weil bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_112685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p D α T
    have h4 := norm4 α
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [frobPoly, quadTr]; linear_combination (T ^ 2) * h4
    · refine ⟨2 * T ^ 2 - quadTr α * T + p, ?_⟩
      simp only [frobPoly]; ring
    · simp only [IsOrdinary, dvd2]
    · simp only [IsAlmostOrdinary, dvd2]
    · simp only [IsPRankZero, dvd2]
  · intro p D hp hp2
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    constructor
    · rintro ⟨α, h1, h2⟩
      rw [dvd2] at h1
      have h := dvdN α h1
      have hy : ¬ (p : ℤ) ∣ α.y := by
        intro hy
        apply h2
        show (p : ℤ) ∣ α.x
        have : (p : ℤ) ∣ α.x * α.x := by
          have := dvd_add h (dvd_mul_of_dvd_right hy (D * α.y))
          simpa using this
        exact hpz.dvd_of_dvd_pow (n := 2) (by simpa [pow_two] using this)
      obtain ⟨r, hr1, hr2⟩ := lemA hp D α.x α.y h hy
      exact ⟨r, hr1, fun hr => h2 (hr2 hr)⟩
    · rintro ⟨r, hr1, hr2⟩
      let α : QuadInt D := ⟨2 * r, 2, ⟨r * r - D, by ring⟩⟩
      refine ⟨α, ?_, ?_⟩
      · rw [dvd2]
        have : quadNorm α = r * r - D := by
          show (2 * r * (2 * r) - D * 2 * 2) / 4 = r * r - D
          rw [show 2 * r * (2 * r) - D * 2 * 2 = 4 * (r * r - D) by ring]
          exact Int.mul_ediv_cancel_left _ (by norm_num)
        rw [this]; exact hr1
      · intro h
        rcases hpz.dvd_or_dvd h with h | h
        · have : p ∣ 2 := by exact_mod_cast h
          have := Nat.le_of_dvd (by norm_num) this
          have := hp.two_le
          omega
        · exact hr2 h
  · intro p D α hp hp16 hD hin hw
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have key : ¬ IsOrdinary p α ↔ α.x = 0 ∧ α.y = 0 := by
      unfold IsOrdinary
      rw [not_not, dvd2]
      constructor
      · intro h1
        have h := dvdN α h1
        have hy : (p : ℤ) ∣ α.y := by
          by_contra hy
          obtain ⟨r, hr1, -⟩ := lemA hp D α.x α.y h hy
          exact hin r hr1
        have hx : (p : ℤ) ∣ α.x := by
          have : (p : ℤ) ∣ α.x * α.x := by
            have := dvd_add h (dvd_mul_of_dvd_right hy (D * α.y))
            simpa using this
          exact hpz.dvd_of_dvd_pow (n := 2) (by simpa [pow_two] using this)
        unfold SatisfiesWeilBound at hw
        have hDy : 0 ≤ D * α.y * α.y := by
          have := mul_nonneg hD.le (mul_self_nonneg α.y); linarith [mul_assoc D α.y α.y]
        have hyy : α.y * α.y ≤ D * α.y * α.y := by
          have := mul_self_nonneg α.y
          have : α.y * α.y * 1 ≤ α.y * α.y * D := mul_le_mul_of_nonneg_left (by omega) this
          linarith [mul_comm (α.y * α.y) D, mul_assoc D α.y α.y]
        exact ⟨lemB α.x hx (by nlinarith [mul_self_nonneg α.x]) hp16,
               lemB α.y hy (by nlinarith [mul_self_nonneg α.x]) hp16⟩
      · rintro ⟨hx, hy⟩
        simp [quadNorm, hx, hy]
    refine ⟨key, ?_⟩
    intro hno T
    obtain ⟨hx, hy⟩ := key.mp hno
    simp [frobPoly, quadTr, quadNorm, hx, hy]; ring
  · intro p D α hp hp16 hD hw ⟨_, h2⟩
    unfold SatisfiesWeilBound at hw
    have hDy : 0 ≤ D * α.y * α.y := by
      have := mul_nonneg hD.le (mul_self_nonneg α.y); linarith [mul_assoc D α.y α.y]
    have hx : α.x = 0 := lemB α.x h2 (by linarith) hp16
    refine ⟨hx, fun T => ?_⟩
    simp only [frobPoly, quadTr, hx]; ring
