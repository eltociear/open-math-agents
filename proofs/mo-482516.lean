import OMAStatements.S_mo_482516
import Mathlib

namespace OMA.S_mo_482516.Pf
open OMA.S_mo_482516 Polynomial Finset

lemma sumRange_eq (m : ℕ) (h : ℕ → ℤ) : sumRange m h = ∑ i ∈ range m, h i := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumRange, ih, Finset.sum_range_succ]

/-! ### general monomial computations on arbitrary sequences -/

lemma mul_monom (p : Poly) (d k : ℕ) :
    polyMul p (polyMonomial d) k = if d ≤ k then p (k - d) else 0 := by
  unfold polyMul
  rw [sumRange_eq]
  simp only [polyMonomial, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (k - d)]
    · rw [if_pos (by omega)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega)]
    · intro hn; exfalso; apply hn; rw [Finset.mem_range]; omega
  · apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

lemma mul_scale (p q : Poly) (a : ℤ) (k : ℕ) :
    polyMul p (polyScale a q) k = a * polyMul p q k := by
  unfold polyMul polyScale
  rw [sumRange_eq, sumRange_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

lemma mul_zero' (p : Poly) (k : ℕ) : polyMul p (fun _ => 0) k = 0 := by
  unfold polyMul; rw [sumRange_eq]; simp

lemma deriv_monom_succ (m : ℕ) :
    polyDeriv (polyMonomial (m + 1)) = polyScale ((m + 1 : ℕ) : ℤ) (polyMonomial m) := by
  funext k
  simp only [polyDeriv, polyMonomial, polyScale]
  by_cases h : k = m
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]; simp

lemma deriv_monom_zero : polyDeriv (polyMonomial 0) = fun _ => 0 := by
  funext k; simp [polyDeriv, polyMonomial]

lemma slOp_monom (σ τ : Poly) (m k : ℕ) :
    slOp σ τ (polyMonomial (m + 2)) k =
      ((m + 2 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * (if m ≤ k then σ (k - m) else 0) +
        ((m + 2 : ℕ) : ℤ) * (if m + 1 ≤ k then τ (k - (m + 1)) else 0) := by
  unfold slOp polyAdd
  rw [deriv_monom_succ (m + 1)]
  have : polyDeriv (polyScale ((m + 1 + 1 : ℕ) : ℤ) (polyMonomial (m + 1))) =
      polyScale ((m + 2 : ℕ) : ℤ) (polyScale ((m + 1 : ℕ) : ℤ) (polyMonomial m)) := by
    funext j
    have := congrFun (deriv_monom_succ m) j
    simp only [polyDeriv, polyScale] at this ⊢
    rw [← this]; ring
  rw [this, mul_scale, mul_scale, mul_scale, mul_monom, mul_monom]
  ring

lemma slOp_monom_one (σ τ : Poly) (k : ℕ) : slOp σ τ (polyMonomial 1) k = τ k := by
  unfold slOp polyAdd
  rw [deriv_monom_succ 0, mul_scale]
  have : polyDeriv (polyScale ((0 + 1 : ℕ) : ℤ) (polyMonomial 0)) = fun _ => 0 := by
    funext j; simp [polyDeriv, polyScale, polyMonomial]
  rw [this, mul_zero', mul_monom]
  simp

lemma slOp_monom_zero (σ τ : Poly) (k : ℕ) : slOp σ τ (polyMonomial 0) k = 0 := by
  unfold slOp polyAdd
  rw [deriv_monom_zero]
  have : polyDeriv (fun _ : ℕ => (0 : ℤ)) = fun _ => 0 := by funext j; simp [polyDeriv]
  rw [this, mul_zero', mul_zero']; simp

/-! ### transport to `ℤ[X]` -/

def c (f : ℤ[X]) : Poly := fun k => f.coeff k

lemma c_mul (f g : ℤ[X]) : polyMul (c f) (c g) = c (f * g) := by
  funext k
  simp only [polyMul, c, sumRange_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma c_deriv (f : ℤ[X]) : polyDeriv (c f) = c (derivative f) := by
  funext k; simp only [polyDeriv, c, coeff_derivative]; push_cast; ring

lemma c_add (f g : ℤ[X]) : polyAdd (c f) (c g) = c (f + g) := by
  funext k; simp [polyAdd, c]

lemma c_sub (f g : ℤ[X]) : polySub (c f) (c g) = c (f - g) := by
  funext k; simp [polySub, c]

lemma c_scale (a : ℤ) (f : ℤ[X]) : polyScale a (c f) = c (C a * f) := by
  funext k; simp [polyScale, c, coeff_C_mul]

lemma c_const (a : ℤ) : polyConst a = c (C a) := by
  funext k; simp only [polyConst, c, coeff_C]

lemma c_monom (d : ℕ) : polyMonomial d = c (X ^ d) := by
  funext k; simp [polyMonomial, c, coeff_X_pow]

lemma c_mulX (f : ℤ[X]) : polyMulX (c f) = c (X * f) := by
  funext k
  rcases k with _ | k
  · simp [polyMulX, c]
  · simp [polyMulX, c, coeff_X_mul]

lemma c_slOp (s t f : ℤ[X]) :
    slOp (c s) (c t) (c f) = c (s * derivative (derivative f) + t * derivative f) := by
  simp only [slOp, c_deriv, c_mul, c_add]

/-! ### Hermite -/

noncomputable def H : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => X * H (n + 1) - ((n + 1 : ℕ) : ℤ[X]) * H n

lemma hermite_eq : ∀ n, hermite n = c (H n) ∧ hermite (n + 1) = c (H (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [hermite, H]; rw [c_const]; simp
    · simp only [hermite, H]; rw [c_monom]; simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show polySub (polyMulX (hermite (m + 1))) (polyScale ((m + 1 : ℕ) : ℤ) (hermite m)) = _
    rw [ih.1, ih.2, c_mulX, c_scale, c_sub]
    simp [H]

lemma H_deriv : ∀ n, derivative (H (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * H n ∧
    derivative (H (n + 2)) = ((n + 2 : ℕ) : ℤ[X]) * H (n + 1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [H], ?_⟩
    simp only [H]
    simp [derivative_mul]; ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    rw [show H (m + 1 + 2) = X * H (m + 2) - ((m + 2 : ℕ) : ℤ[X]) * H (m + 1) from rfl]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_natCast, one_mul,
      zero_mul, zero_add]
    rw [ih.1, ih.2]
    rw [show H (m + 2) = X * H (m + 1) - ((m + 1 : ℕ) : ℤ[X]) * H m from rfl]
    push_cast; ring

lemma H_eig (n : ℕ) : derivative (derivative (H n)) - X * derivative (H n) = -(n : ℤ[X]) * H n := by
  rcases n with _ | _ | m
  · simp [H]
  · simp [H]
  · rw [(H_deriv m).2, derivative_mul, derivative_natCast, zero_mul, zero_add,
      (H_deriv m).1]
    rw [show H (m + 2) = X * H (m + 1) - ((m + 1 : ℕ) : ℤ[X]) * H m from rfl]
    push_cast; ring

/-! ### Chebyshev -/

noncomputable def T : ℕ → ℤ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * (X * T (n + 1)) - T n

noncomputable def U : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C 2 * X
  | n + 2 => C 2 * (X * U (n + 1)) - U n

lemma chebT_eq : ∀ n, chebT n = c (T n) ∧ chebT (n + 1) = c (T (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [chebT, T]; rw [c_const]; simp
    · simp only [chebT, T]; rw [c_monom]; simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show polySub (polyScale 2 (polyMulX (chebT (m + 1)))) (chebT m) = _
    rw [ih.1, ih.2, c_mulX, c_scale, c_sub]
    rfl

lemma chebU_eq : ∀ n, chebU n = c (U n) ∧ chebU (n + 1) = c (U (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [chebU, U]; rw [c_const]; simp
    · simp only [chebU, U]; rw [c_monom, c_scale]; simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show polySub (polyScale 2 (polyMulX (chebU (m + 1)))) (chebU m) = _
    rw [ih.1, ih.2, c_mulX, c_scale, c_sub]
    rfl

lemma T_rec (n : ℕ) : T (n + 2) = 2 * X * T (n + 1) - T n := by
  rw [show T (n + 2) = C 2 * (X * T (n + 1)) - T n from rfl]
  simp; ring

lemma T_aux : ∀ n, (1 - X ^ 2) * derivative (T (n + 1)) =
      ((n + 1 : ℕ) : ℤ[X]) * T n - ((n + 1 : ℕ) : ℤ[X]) * X * T (n + 1) ∧
    (1 - X ^ 2) * derivative (T (n + 2)) =
      ((n + 2 : ℕ) : ℤ[X]) * T (n + 1) - ((n + 2 : ℕ) : ℤ[X]) * X * T (n + 2) := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simp [T]; ring, ?_⟩
    rw [T_rec 0]
    simp [T, derivative_mul]; ring
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have r1 := T_rec (m + 1)
    have r0 := T_rec m
    rw [r1]
    simp only [derivative_sub, derivative_mul, derivative_X, derivative_ofNat, zero_mul,
      zero_add, mul_one, one_mul]
    have A1 := ih.2
    have A0 := ih.1
    push_cast at A1 A0 ⊢
    linear_combination (2 * X) * A1 - A0 - ((m : ℤ[X]) + 1) * r0

lemma T_eig : ∀ n, (1 - X ^ 2) * derivative (derivative (T n)) - X * derivative (T n) =
      -((n : ℤ[X]) * (n : ℤ[X])) * T n ∧
    (1 - X ^ 2) * derivative (derivative (T (n + 1))) - X * derivative (T (n + 1)) =
      -(((n + 1 : ℕ) : ℤ[X]) * ((n + 1 : ℕ) : ℤ[X])) * T (n + 1) := by
  intro n
  induction n with
  | zero => exact ⟨by simp [T], by simp [T]⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have r := T_rec m
    have a := (T_aux m).1
    have e1 := ih.2
    have e0 := ih.1
    rw [show m + 1 + 1 = m + 2 from rfl, r]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_X, derivative_ofNat,
      zero_mul, zero_add, mul_one, one_mul]
    push_cast at a e1 e0 ⊢
    linear_combination (2 * X) * e1 + 4 * a - e0

noncomputable def D : ℕ → ℤ[X]
  | 0 => 1
  | 1 => C (-2) * X ^ 1
  | 2 => 1
  | _ + 3 => 0

lemma hD (j : ℕ) : chebDenom j = c (D j) := by
  rcases j with _ | _ | _ | j
  · show polyConst 1 = c 1; rw [c_const, map_one]
  · show polyScale (-2) (polyMonomial 1) = c (C (-2) * X ^ 1); rw [c_monom, c_scale]
  · show polyConst 1 = c 1; rw [c_const, map_one]
  · show polyConst 0 = c 0; rw [c_const, map_zero]

lemma denom_sum (V : ℕ → ℤ[X]) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 3), D j * V (m + 2 - j) = V (m + 2) + C (-2) * X ^ 1 * V (m + 1) + V m := by
  rw [← Finset.sum_range_add_sum_Ico _ (show 3 ≤ m + 3 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico 3 (m + 3)), add_zero]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, D]
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, Nat.sub_zero]
    ring
  · intro j hj
    rw [Finset.mem_Ico] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    simp [D]

/-! ### Laguerre -/

noncomputable def Lg : ℕ → ℤ[X]
  | 0 => 1
  | 1 => 1 - X
  | n + 2 => ((2 * n + 3 : ℕ) : ℤ[X]) * Lg (n + 1) - X * Lg (n + 1) -
      (((n + 1) * (n + 1) : ℕ) : ℤ[X]) * Lg n

lemma lag_eq : ∀ n, laguerreInt n = c (Lg n) ∧ laguerreInt (n + 1) = c (Lg (n + 1)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [laguerreInt, Lg]; rw [c_const]; simp
    · simp only [laguerreInt, Lg]; rw [c_const, c_monom, c_sub]; simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    show polySub (polySub (polyScale ((2 * m + 3 : ℕ) : ℤ) (laguerreInt (m + 1)))
                 (polyMulX (laguerreInt (m + 1))))
        (polyScale (((m + 1) * (m + 1) : ℕ) : ℤ) (laguerreInt m)) = _
    rw [ih.1, ih.2, c_mulX, c_scale, c_scale, c_sub, c_sub]
    simp [Lg]

lemma Lg_rec (m : ℕ) : Lg (m + 2) = (2 * (m : ℤ[X]) + 3 - X) * Lg (m + 1) -
    ((m : ℤ[X]) + 1) ^ 2 * Lg m := by
  rw [show Lg (m + 2) = ((2 * m + 3 : ℕ) : ℤ[X]) * Lg (m + 1) - X * Lg (m + 1) -
      (((m + 1) * (m + 1) : ℕ) : ℤ[X]) * Lg m from rfl]
  push_cast; ring

lemma Lg_AB : ∀ m : ℕ,
    (derivative (Lg (m + 1)) - ((m : ℤ[X]) + 1) * derivative (Lg m) = -((m : ℤ[X]) + 1) * Lg m) ∧
    (X * derivative (Lg (m + 1)) = ((m : ℤ[X]) + 1) * Lg (m + 1) - ((m : ℤ[X]) + 1) ^ 2 * Lg m) := by
  intro m
  induction m with
  | zero => refine ⟨by simp [Lg], by simp [Lg] <;> ring⟩
  | succ m ih =>
    obtain ⟨A, B⟩ := ih
    have r := Lg_rec m
    have dr : derivative (Lg (m + 2)) = (-1) * Lg (m + 1) +
        (2 * (m : ℤ[X]) + 3 - X) * derivative (Lg (m + 1)) -
        ((m : ℤ[X]) + 1) ^ 2 * derivative (Lg m) := by
      rw [r]
      simp only [derivative_sub, derivative_mul, derivative_add, derivative_X, derivative_natCast,
        derivative_ofNat, derivative_pow, derivative_one, zero_mul, zero_add, mul_zero, add_zero,
        sub_zero]
      ring
    push_cast
    refine ⟨?_, ?_⟩
    · rw [show m + 1 + 1 = m + 2 from rfl, dr]
      linear_combination ((m : ℤ[X]) + 1) * A - B
    · rw [show m + 1 + 1 = m + 2 from rfl, dr, r]
      linear_combination (X * ((m : ℤ[X]) + 1)) * A + (((m : ℤ[X]) + 2) - X) * B

lemma Lg_eig (n : ℕ) : X * derivative (derivative (Lg n)) + (1 - X) * derivative (Lg n) =
    -(n : ℤ[X]) * Lg n := by
  rcases n with _ | m
  · simp [Lg]
  · obtain ⟨A, B⟩ := Lg_AB m
    have dB := congrArg derivative B
    simp only [derivative_mul, derivative_X, derivative_sub, derivative_add, derivative_pow,
      derivative_natCast, derivative_one, one_mul, zero_mul, zero_add, add_zero, mul_zero] at dB
    push_cast
    linear_combination dB + ((m : ℤ[X]) + 1) * A - B

end OMA.S_mo_482516.Pf

open OMA.S_mo_482516 OMA.S_mo_482516.Pf Polynomial in
/-- Coefficient computations on monomials for the Bochner part; for the classical families,
transport the coefficient-sequence operations to `ℤ[X]` and prove the identities there by
(two-step) induction on the three-term recurrences. -/
theorem OMA.solution : type_of% @OMA.S_mo_482516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ τ h1 h2
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h1 k hk
      rwa [slOp_monom_one] at this
    · have := h2 k hk
      rw [show (2 : ℕ) = 0 + 2 from rfl, slOp_monom] at this
      have ht := h1 (k - 1) (by omega)
      rw [slOp_monom_one] at ht
      rw [if_pos (by omega), if_pos (by omega), Nat.sub_zero, ht] at this
      simp at this
      exact this
  · intro σ τ n hσ hτ
    rcases n with _ | _ | m
    · refine ⟨fun k _ => slOp_monom_zero σ τ k, ?_⟩
      rw [slOp_monom_zero]; simp
    · refine ⟨fun k hk => by rw [slOp_monom_one]; exact hτ k hk, ?_⟩
      rw [slOp_monom_one]; simp
    · refine ⟨fun k hk => ?_, ?_⟩
      · rw [slOp_monom, if_pos (by omega), if_pos (by omega), hσ _ (by omega), hτ _ (by omega)]
        simp
      · rw [slOp_monom, if_pos (by omega), if_pos (by omega)]
        rw [show m + 2 - m = 2 by omega, show m + 2 - (m + 1) = 1 by omega]
        push_cast; ring
  · intro n k
    refine ⟨?_, ?_⟩
    · rw [(hermite_eq n).2, (hermite_eq n).1, c_deriv, c_scale, (H_deriv n).1]
      simp [c]
    · rw [(hermite_eq n).1, c_const, c_monom, c_scale, c_scale, c_slOp]
      have := H_eig n
      simp only [c]
      congr 1
      simp only [map_one, one_mul, map_neg, map_natCast]
      linear_combination this
  · intro n k
    refine ⟨?_, ?_, ?_⟩
    · rw [(chebT_eq n).1, c_const, c_monom, c_monom, c_sub, c_scale, c_scale, c_slOp]
      have := (T_eig n).1
      simp only [c]
      congr 1
      simp only [map_one, one_mul, map_neg, map_natCast, map_mul]
      linear_combination this
    · have hU : ∀ j, chebU j = c (U j) := fun j => (chebU_eq j).1
      simp only [fpsMul, sumRange_eq, hU, hD, c_mul, c]
      rw [← Polynomial.finset_sum_coeff]
      rcases n with _ | _ | m
      · simp [D, U, polyConst, coeff_one]
      · simp [Finset.sum_range_succ, D, U]
      · rw [denom_sum, if_neg (by omega)]
        rw [show U (m + 2) = C 2 * (X * U (m + 1)) - U m from rfl]
        have : C 2 * (X * U (m + 1)) - U m + C (-2) * X ^ 1 * U (m + 1) + U m = 0 := by
          simp only [map_neg, pow_one]; ring
        rw [this]; simp
    · have hT : ∀ j, chebT j = c (T j) := fun j => (chebT_eq j).1
      simp only [fpsMul, sumRange_eq, hT, hD, c_mul, c]
      rw [← Polynomial.finset_sum_coeff]
      rcases n with _ | _ | m
      · simp [D, T, polyConst, coeff_one]
      · simp [Finset.sum_range_succ, D, T, polyScale, polyMonomial, coeff_X]
        rcases eq_or_ne k 1 with h | h
        · subst h; norm_num
        · rw [if_neg (Ne.symm h), if_neg h]; simp; exact Ne.symm h
      · rw [denom_sum, if_neg (by omega), if_neg (by omega)]
        rw [show T (m + 2) = C 2 * (X * T (m + 1)) - T m from rfl]
        have : C 2 * (X * T (m + 1)) - T m + C (-2) * X ^ 1 * T (m + 1) + T m = 0 := by
          simp only [map_neg, pow_one]; ring
        rw [this]; simp
  · intro n k
    refine ⟨?_, ?_⟩
    · rw [(lag_eq n).2, (lag_eq n).1, c_deriv, c_deriv, c_scale, c_sub, c_scale]
      have := (Lg_AB n).1
      simp only [c]
      congr 1
      simp only [map_neg, map_natCast]
      push_cast
      linear_combination this
    · rw [(lag_eq n).1, c_const, c_monom, c_sub, c_slOp, c_scale]
      have := Lg_eig n
      simp only [c]
      congr 1
      simp only [map_one, pow_one, map_neg, map_natCast]
      linear_combination this
  · decide +kernel
