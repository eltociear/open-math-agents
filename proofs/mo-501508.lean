import OMAStatements.S_mo_501508
import Mathlib
namespace OMA.P_mo_501508

lemma key (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (5 ^ n) * (2 : ℤ) ^ (5 ^ n) + 1 := by
  have h := dvd_sub_pow_of_dvd_sub (p := 5) (a := (4 : ℤ)) (b := -1) (by norm_num) n
  have ho : Odd (5 ^ n) := Odd.pow (by decide)
  rw [ho.neg_one_pow] at h
  have e : (2 : ℤ) ^ (5 ^ n) * (2 : ℤ) ^ (5 ^ n) = (4 : ℤ) ^ (5 ^ n) := by
    rw [← mul_pow]; norm_num
  rw [e]; push_cast at h; simpa using h

lemma step (n : ℕ) : (5 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (5 ^ (n + 1)) - (2 : ℤ) ^ (5 ^ n) := by
  have h := dvd_sub_pow_of_dvd_sub (p := 5) (a := (16 : ℤ)) (b := 1) (by norm_num) n
  have e : (2 : ℤ) ^ (5 ^ (n + 1)) - (2 : ℤ) ^ (5 ^ n)
      = (2 : ℤ) ^ (5 ^ n) * ((16 : ℤ) ^ (5 ^ n) - 1 ^ (5 ^ n)) := by
    have : (16 : ℤ) = 2 ^ 4 := by norm_num
    rw [this, ← pow_mul, one_pow, mul_sub, ← pow_add, pow_succ]
    ring_nf
  rw [e]; push_cast at h; exact Dvd.dvd.mul_left h _

end OMA.P_mo_501508

open OMA.S_mo_501508 in
/-- Sums of three rational squares vanish only at 0; (1,0,1) is on the minus conic; and
u n = 2^(5^n) is a compatible system of square roots of -1 mod 5^(n+1) (Hensel via
`dvd_sub_pow_of_dvd_sub`), which makes z ↦ ±u z the required isomorphisms. -/
theorem OMA.solution : type_of% @OMA.S_mo_501508.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y, z⟩ h
    simp only [plus] at h
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
    subst hx hy hz; rfl
  · refine ⟨(1, 0, 1), by simp, by simp [minus]⟩
  · refine ⟨fun n => (2 : ℤ) ^ (5 ^ n), by norm_num, fun n => ⟨OMA.P_mo_501508.step n, ?_⟩⟩
    intro A _ h5
    obtain ⟨k, hk⟩ := OMA.P_mo_501508.key n
    have ha : ((((2 : ℤ) ^ (5 ^ n) : ℤ) : A)) * (((2 : ℤ) ^ (5 ^ n) : ℤ) : A) = -1 := by
      have := congrArg (fun z : ℤ => (z : A)) hk
      simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_pow, Int.cast_ofNat] at this
      rw [h5, zero_mul] at this
      push_cast
      linear_combination this
    intro a p
    have ha' : a * a = -1 := ha
    obtain ⟨x, y, z⟩ := p
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [scaleZ, Prod.mk.injEq, true_and]; linear_combination (-z) * ha'
    · simp only [scaleZ, Prod.mk.injEq, true_and]; linear_combination (-z) * ha'
    · simp only [scaleZ, plus, minus]; linear_combination (-z^2) * ha'
    · simp only [scaleZ, plus, minus]; linear_combination (z^2) * ha'
