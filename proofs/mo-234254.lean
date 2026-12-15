import OMAStatements.S_mo_234254
namespace OMA.P_mo_234254
open MvPolynomial OMA.S_mo_234254

noncomputable def lin : MvPolynomial (Fin 9) ℂ := X 0 + X 1 - 1

noncomputable def F : System
  | .linear => X 2
  | .quadratic i => if i = 0 then X 2 ^ 2 else if i = 1 then X 0 * X 1 else X 2 ^ 2 + lin
  | .cubic i => X (⟨i.val % 6 + 3, by omega⟩ : Fin 9) ^ 3
  | .quartic _ => X 2 ^ 4

def p : Point := ![1, 0, 0, 0, 0, 0, 0, 0, 0]

@[simp] lemma zero6 (k : Fin 6) : (![0, 0, 0, 0, 0, 0] : Fin 6 → ℂ) k = 0 := by
  fin_cases k <;> rfl

lemma lin_deg : lin.totalDegree < 2 := by
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 9) ℂ).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans ?_
    simp [totalDegree_X]
  have : lin.totalDegree ≤ 1 := by
    unfold lin
    refine (totalDegree_sub _ _).trans ?_
    simp [h1]
  omega

lemma deg_mul01 : (X 0 * X 1 : MvPolynomial (Fin 9) ℂ).totalDegree = 2 := by
  have : (X 0 * X 1 : MvPolynomial (Fin 9) ℂ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul]
  rw [this, totalDegree_monomial _ one_ne_zero]
  simp [Finsupp.sum_add_index', Finsupp.sum_single_index]

lemma degF : ∀ e, (F e).totalDegree = degree e := by
  intro e
  cases e with
  | linear => simp [F, degree, totalDegree_X]
  | quadratic i =>
    simp only [F, degree]
    split_ifs
    · simp [totalDegree_X_pow]
    · exact deg_mul01
    · rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [totalDegree_X_pow]; exact lin_deg), totalDegree_X_pow]
  | cubic i => simp [F, degree, totalDegree_X_pow]
  | quartic i => simp [F, degree, totalDegree_X_pow]

end OMA.P_mo_234254

open OMA.P_mo_234254 in
/-- Explicit system: x2, x2^2 force s(s-1)=0 on intermediate fibers; other equations cut out {e0, e1}. -/
theorem OMA.solution : type_of% @OMA.S_mo_234254.main := by
  refine ⟨F, p, degF, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [p, Equiv.swap_apply_def] at this
  · ext x
    simp only [OMA.S_mo_234254.zeros, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have h2 : x 2 = 0 := by simpa [F] using h .linear
      have h01 : x 0 * x 1 = 0 := by simpa [F] using h (.quadratic 1)
      have hl : x 0 + x 1 - 1 = 0 := by
        have := h (.quadratic 2); simp [F, lin, h2] at this; linear_combination this
      have hc : ∀ j : Fin 6, x ⟨j.val + 3, by omega⟩ = 0 := by
        intro j
        have := h (.cubic ⟨j.val, by omega⟩)
        simp only [F, MvPolynomial.eval_pow, MvPolynomial.eval_X] at this
        have hj : (⟨j.val % 6 + 3, by omega⟩ : Fin 9) = ⟨j.val + 3, by omega⟩ := by
          ext; simp [Nat.mod_eq_of_lt j.isLt]
        rw [hj] at this
        exact pow_eq_zero_iff (by norm_num) |>.mp this
      have h3 : x 3 = 0 := hc 0
      have h4 : x 4 = 0 := hc 1
      have h5 : x 5 = 0 := hc 2
      have h6 : x 6 = 0 := hc 3
      have h7 : x 7 = 0 := hc 4
      have h8 : x 8 = 0 := hc 5
      rcases mul_eq_zero.mp h01 with h0 | h1
      · right; funext i; fin_cases i <;>
          simp_all [p, Equiv.swap_apply_def] <;> linear_combination hl
      · left; funext i; fin_cases i <;>
          simp_all [p] <;> linear_combination hl
    · rintro (rfl | rfl) e
      · cases e <;> simp [F, p, lin] <;> (try split_ifs) <;> simp_all
      · cases e <;> simp [F, p, lin, Equiv.swap_apply_def] <;> (try split_ifs) <;> simp_all
  · intro a
    refine ⟨by simp [OMA.S_mo_234254.fiber], ?_⟩
    intro ha t ht0 ht1
    ext x
    simp only [OMA.S_mo_234254.fiber, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have e1 := h .linear
    have e2 := h (.quadratic 0)
    simp [F] at e1 e2
    rw [e1] at e2
    have : (1 - t) * (1 - t - 1) * a 2 ^ 2 = 0 := by linear_combination e2
    have hs : (1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have hs1 : (1 - t - 1) ≠ 0 := by simpa using ht0
    simp_all
