import OMAStatements.S_mo_59088
import Mathlib

namespace OMA.P_mo_59088
open OMA.S_mo_59088

lemma frob {K : Type} [Field K] [ExpChar K 5] (x y : K) (h : onCurve x y) :
    onCurve (x^5) (y^5) := by
  unfold onCurve at *
  rw [← pow_mul, show 5 * 2 = 2 * 5 by rfl, pow_mul, h, sub_pow_expChar, ← pow_mul]

lemma iter {K J : Type} [Field K] [ExpChar K 5] (aj : K → K → J) (F : J → J)
    (hF : ∀ x y, onCurve x y → F (aj x y) = aj (x^5) (y^5)) :
    ∀ k : ℕ, ∀ x y, onCurve x y →
      onCurve (x^(5^k)) (y^(5^k)) ∧ F^[k] (aj x y) = aj (x^(5^k)) (y^(5^k)) := by
  intro k
  induction k with
  | zero => intro x y h; simpa using h
  | succ k ih =>
    intro x y h
    obtain ⟨h1, h2⟩ := ih x y h
    rw [Function.iterate_succ_apply', h2, hF _ _ h1, ← pow_mul, ← pow_mul, ← pow_succ]
    refine ⟨?_, rfl⟩
    have := frob _ _ h1
    rwa [← pow_mul, ← pow_mul, ← pow_succ] at this

end OMA.P_mo_59088

open OMA.S_mo_59088 OMA.P_mo_59088 in
/-- Frobenius preserves y² = x⁵ - x in characteristic 5; (0,0) shows F ≠ 0; for n > 0 pick x with x^(5^n) ≠ x (X^(5^n) - X has finitely many roots in the infinite field) and a square root y of x⁵ - x. -/
theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  refine ⟨fun x y h => frob x y h, ?_⟩
  intro J _ aj F hne hinj hF
  have h00 : onCurve (0 : K) 0 := by unfold onCurve; norm_num
  refine ⟨⟨aj 0 0, ?_⟩, fun x y h => ⟨x^5, y^5, frob x y h, hF x y h⟩, ?_⟩
  · rw [hF 0 0 h00]
    have := hne 0 0 h00
    simpa using this
  · intro n hn
    have hN : 1 < 5^n := Nat.one_lt_pow hn.ne' (by norm_num)
    obtain ⟨x, hx⟩ : ∃ x : K, x^(5^n) ≠ x := by
      by_contra hall
      push Not at hall
      apply FiniteField.X_pow_card_sub_X_ne_zero K hN
      apply Polynomial.eq_zero_of_infinite_isRoot
      convert Set.infinite_univ (α := K)
      ext x
      simp [hall x]
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x^5 - x) (by norm_num : 0 < 2)
    have hc : onCurve x y := hy
    refine ⟨x, y, hc, ?_⟩
    rw [(iter aj F hF n x y hc).2]
    intro h
    exact hx (hinj _ _ _ _ (iter aj F hF n x y hc).1 hc h)
