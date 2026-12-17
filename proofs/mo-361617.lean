import OMAStatements.S_mo_361617
import Mathlib

namespace OMA.P_mo_361617
open OMA.S_mo_361617

theorem prodFin_eq {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    prodFin n f = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodFin, ih, Finset.prod_range_succ]

theorem sumFin_eq {R : Type} [CommRing R] (n : Nat) (f : Nat → R) :
    sumFin n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumFin, ih, Finset.sum_range_succ]

end OMA.P_mo_361617

open OMA.P_mo_361617 in
/-- Local factors: (1-αT)(1+αT) = 1-α²T² and twisted ramified factor is 1; traces split by
the value χ(p)^k; functional equations are field algebra; a zero dual shows non-deducibility. -/
theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ st d α T
    cases st <;>
      simp only [OMA.S_mo_361617.baseChangeEulerInv, OMA.S_mo_361617.twistedEulerInv,
        OMA.S_mo_361617.eulerInv, OMA.S_mo_361617.twistChar, prodFin_eq, ← Finset.prod_mul_distrib]
    · simp
    · apply Finset.prod_congr rfl; intro i _; ring
    · simp
  · intro F _ st d k α hk
    cases st <;> simp only [OMA.S_mo_361617.baseChangeTrace, OMA.S_mo_361617.twistChar]
    · ring
    · split_ifs with h
      · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
        subst hm; rw [pow_mul]; norm_num; ring
      · obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        subst hm; rw [pow_succ, pow_mul]; norm_num
    · rw [zero_pow (by omega)]; ring
  · intro F _ ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK s h1 h2 h3 h4 h5
    rw [h1, h3, h2]
    constructor
    · intro h; rw [h]; field_simp
    · intro h
      have : ΛMdual (1 - s) * (εM s * ΛMχ s - εMK s * ΛMχdual (1 - s)) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' h5
      · field_simp; linear_combination h'
  · intro F _ εM εMdual εMK εMKdual s h1 h2
    have a : εM s ≠ 0 := by intro h; rw [h, zero_mul] at h1; exact zero_ne_one h1
    have b : εMdual (1 - s) ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
    field_simp
    linear_combination h2 - h1
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0,
      fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp
