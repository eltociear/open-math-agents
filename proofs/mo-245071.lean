import OMAStatements.S_mo_245071
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

namespace OMA.P_mo_245071

open OMA.S_mo_245071

def eqv (K : Type) [Field K] : PairExt K ≃ QuadraticAlgebra K (-1) 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun q := ⟨q.re, q.im⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fact_neg (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

theorem sqrt_ex (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hs : ∀ t : K, 0 ≤ t → ∃ s : K, s * s = t) (a b : K) :
    ∃ x y : K, x * x - y * y = a ∧ x * y + y * x = b := by
  obtain ⟨r0, hr0⟩ := hs (a ^ 2 + b ^ 2) (by positivity)
  set r := |r0| with hr
  have hrr : r * r = a ^ 2 + b ^ 2 := by rw [hr, abs_mul_abs_self, hr0]
  have hr0' : 0 ≤ r := abs_nonneg _
  have hra : |a| ≤ r := by
    apply abs_le_of_sq_le_sq' _ hr0' |>.elim
    · intro h1 h2; exact abs_le.2 ⟨h1, h2⟩
    nlinarith [sq_nonneg b]
  have h1 : 0 ≤ (r + a) / 2 := by have := neg_abs_le a; linarith
  have h2 : 0 ≤ (r - a) / 2 := by have := le_abs_self a; linarith
  obtain ⟨x, hx⟩ := hs _ h1
  obtain ⟨y, hy⟩ := hs _ h2
  have hxy : (2 * x * y) * (2 * x * y) = b * b := by
    have : (2 * x * y) * (2 * x * y) = 4 * (x * x) * (y * y) := by ring
    rw [this, hx, hy]
    nlinarith [hrr]
  rcases mul_self_eq_mul_self_iff.1 hxy with h | h
  · exact ⟨x, y, by rw [hx, hy]; ring, by linarith⟩
  · exact ⟨x, -y, by rw [neg_mul_neg, hx, hy]; ring, by linarith⟩

end OMA.P_mo_245071

/-- Transport the field structure of the quadratic algebra K[√-1] (−1 is not a square in an ordered field); square roots via the half-angle formula. -/
theorem OMA.solution : type_of% @OMA.S_mo_245071.main := by
  intro K _ _ _
  have := OMA.P_mo_245071.fact_neg K
  let e := OMA.P_mo_245071.eqv K
  letI inst : Field (OMA.S_mo_245071.PairExt K) := e.field
  have hmul : ∀ z w : OMA.S_mo_245071.PairExt K,
      z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := by
    intro z w
    change e.symm (e z * e w) = _
    simp only [e, OMA.P_mo_245071.eqv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, OMA.S_mo_245071.PairExt.mk.injEq]
    constructor <;> ring
  have hadd : ∀ z w : OMA.S_mo_245071.PairExt K,
      z + w = ⟨z.re + w.re, z.im + w.im⟩ := by
    intro z w
    change e.symm (e z + e w) = _
    simp only [e, OMA.P_mo_245071.eqv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  refine ⟨inst, fun z w => ⟨hadd z w, hmul z w⟩, ?_, ?_⟩
  · rw [hmul]
    change _ = e.symm (-(e (e.symm 1)))
    simp only [e, OMA.P_mo_245071.eqv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one, OMA.S_mo_245071.PairExt.mk.injEq]
    constructor <;> ring
  · intro hs z
    obtain ⟨x, y, h1, h2⟩ := OMA.P_mo_245071.sqrt_ex K hs z.re z.im
    refine ⟨⟨x, y⟩, ?_⟩
    rw [hmul]
    cases z
    simp only [OMA.S_mo_245071.PairExt.mk.injEq] at h1 h2 ⊢
    exact ⟨h1, h2⟩
