import OMAStatements.S_mo_295778
import Mathlib.Tactic

namespace OMA.P_mo_295778

open Polynomial

theorem fact_split (p : ℂ[X]) (a : ℂ) (h : p.derivative.eval a = 0) :
    (X - C a) * (p.derivative /ₘ (X - C a)) = p.derivative :=
  (mul_divByMonic_eq_iff_isRoot).2 h

end OMA.P_mo_295778

open Polynomial OMA.S_mo_295778 in
/-- Write p' = (X - q_j) g; then the direction C(1/p''(q_j)) g is the Lagrange basis polynomial and differentiating the factorization twice gives g'(q_i), g''(q_i), whence the matrix entry. -/
theorem OMA.solution : type_of% @OMA.S_mo_295778.main := by
  intro n hn p _ hdeg _ q h hcrit hnd hinj hh
  have hqinj : ∀ i j, i ≠ j → q i - q j ≠ 0 := by
    intro i j hij hq
    apply hij; apply hinj; simp only; rw [sub_eq_zero.mp hq]
  -- general facts for a fixed j
  have key : ∀ j, let g := p.derivative /ₘ (X - C (q j));
      g.eval (q j) = p.derivative.derivative.eval (q j) ∧
      (∀ i, i ≠ j → g.eval (q i) = 0) ∧
      (∀ i, g.derivative.eval (q i) * (q i - q j) =
        p.derivative.derivative.eval (q i) - g.eval (q i)) ∧
      (∀ i, g.derivative.derivative.eval (q i) * (q i - q j) =
        p.derivative.derivative.derivative.eval (q i) - 2 * g.derivative.eval (q i)) := by
    intro j g
    have hs : (X - C (q j)) * g = p.derivative := OMA.P_mo_295778.fact_split p (q j) (hcrit j)
    have h2 : p.derivative.derivative = g + (X - C (q j)) * g.derivative := by
      rw [← hs, derivative_mul]; simp
    have h3 : p.derivative.derivative.derivative =
        2 * g.derivative + (X - C (q j)) * g.derivative.derivative := by
      rw [h2, derivative_add, derivative_mul]; simp; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h2]; simp
    · intro i hij
      have := hcrit i
      rw [← hs] at this
      simp only [eval_mul, eval_sub, eval_X, eval_C] at this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (hqinj i j hij)
      · exact h0
    · intro i; rw [h2]; simp; ring
    · intro i; rw [h3]; simp; ring
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · unfold canonicalDirection
    refine lt_of_le_of_lt (natDegree_C_mul_le _ _) ?_
    rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C]
    have := natDegree_derivative_le p
    omega
  · intro i
    obtain ⟨k1, k2, -, -⟩ := key j
    unfold canonicalDirection
    rw [eval_mul, eval_C]
    split_ifs with hij
    · subst hij; rw [k1]; exact inv_mul_cancel₀ (hnd i)
    · rw [k2 i hij, mul_zero]
  · intro i j
    unfold deformationMatrix
    split_ifs with hij
    · rfl
    obtain ⟨-, k2, k3, k4⟩ := key j
    have hd := hqinj i j hij
    have hA := hnd i
    have hB := hnd j
    have hj : h j ≠ 0 := by
      intro h0; have := hh j; rw [h0] at this; simp at this; exact hB this.symm
    have e1 := k3 i
    have e2 := k4 i
    rw [k2 i hij, sub_zero] at e1
    unfold frameVariation hessianVariation canonicalDirection
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
    set g := p.derivative /ₘ (X - C (q j))
    set A := p.derivative.derivative.eval (q i)
    set T := p.derivative.derivative.derivative.eval (q i)
    set g1 := g.derivative.eval (q i)
    set g2 := g.derivative.derivative.eval (q i)
    have hg1 : g1 = A / (q i - q j) := by field_simp; linear_combination e1
    have hg2 : g2 = (T - 2 * g1) / (q i - q j) := by field_simp; linear_combination e2
    have hc : (p.derivative.derivative.eval (q j))⁻¹ = h j ^ 2 := (hh j).symm
    rw [hc, hg2, hg1]
    field_simp
    ring
