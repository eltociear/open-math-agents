import OMAStatements.S_mo_251258
import Mathlib

namespace OMA.Mo251258Count

lemma pow5_inj (p : ℕ) [Fact p.Prime] (h5 : p % 5 = 2 ∨ p % 5 = 3) :
    Function.Injective (fun x : ZMod p => x ^ 5) := by
  intro x y hxy
  simp only at hxy
  have hp := (Fact.out : p.Prime)
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow (by norm_num)] at hxy
    exact pow_eq_zero_iff (by norm_num) |>.mp hxy
  have hx : x ≠ 0 := by
    intro hx; subst hx
    rw [zero_pow (by norm_num)] at hxy
    exact hy ((pow_eq_zero_iff (by norm_num)).mp hxy.symm)
  set z := x / y with hz
  have hz0 : z ≠ 0 := div_ne_zero hx hy
  have hz5 : z ^ 5 = 1 := by
    rw [hz, div_pow, hxy, div_self (pow_ne_zero _ hy)]
  have h1 : orderOf z ∣ 5 := orderOf_dvd_of_pow_eq_one hz5
  have h2 : orderOf z ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hz0
  have hord : orderOf z = 1 := by
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h1 with h | h
    · exact h
    · rw [h] at h2
      have := hp.two_le
      omega
  rw [orderOf_eq_one_iff] at hord
  rw [hz, div_eq_one_iff_eq hy] at hord
  exact hord

end OMA.Mo251258Count

open OMA.Mo251258Count in
theorem OMA.solution : type_of% @OMA.S_mo_251258.main := by
  intro p _ h5
  have hinj := pow5_inj p h5
  have hbij : Function.Bijective (fun x : ZMod p => x ^ 5) := hinj.bijective_of_finite
  have key : Function.Bijective
      (fun q : {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 5 - 1} => q.1.2) := by
    constructor
    · rintro ⟨⟨x1, y1⟩, h1⟩ ⟨⟨x2, y2⟩, h2⟩ hy
      simp only at hy h1 h2
      subst hy
      have : x1 ^ 5 = x2 ^ 5 := by linear_combination h2 - h1
      have := hinj this
      subst this
      rfl
    · intro y
      obtain ⟨x, hx⟩ := hbij.2 (y ^ 2 + 1)
      refine ⟨⟨(x, y), ?_⟩, rfl⟩
      simp only at hx ⊢
      rw [hx]; ring
  rw [Fintype.card_congr (Equiv.ofBijective _ key), ZMod.card]
