import OMAStatements.S_mo_296493
import Mathlib

namespace OMA.P_mo_296493
open Polynomial OMA.S_mo_296493

noncomputable def Lp (N : ℕ) : ℚ[X] :=
  ∑ m ∈ Finset.Ico 1 N, C (((-1 : ℚ) ^ (m - 1)) / (m : ℚ)) * X ^ m

noncomputable def Sp (N n : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range n, C (1 / (Nat.factorial k : ℚ)) * Lp N ^ k

lemma X_dvd_Lp (N : ℕ) : X ∣ Lp N := by
  apply Finset.dvd_sum
  intro m hm
  have hm1 : 1 ≤ m := (Finset.mem_Ico.1 hm).1
  exact Dvd.dvd.mul_left (dvd_pow_self X (by omega)) _

lemma deriv_Lp (n : ℕ) : (1 + X) * derivative (Lp (n + 1)) = 1 - (-X) ^ n := by
  have h1 : derivative (Lp (n + 1)) = ∑ k ∈ Finset.range n, (-X : ℚ[X]) ^ k := by
    unfold Lp
    rw [derivative_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k _
    rw [derivative_C_mul_X_pow]
    have e1 : 1 + k - 1 = k := by omega
    have e2 : (-1 : ℚ) ^ k / ((1 + k : ℕ) : ℚ) * ((1 + k : ℕ) : ℚ) = (-1) ^ k :=
      div_mul_cancel₀ _ (by positivity)
    rw [e1, e2, neg_pow (X : ℚ[X]) k, C_pow, C_neg, C_1]
  have h2 := geom_sum_mul (-X : ℚ[X]) n
  rw [h1]
  linear_combination (-1 : ℚ[X]) * h2

lemma deriv_Sp (N n : ℕ) : derivative (Sp N (n + 1)) = Sp N n * derivative (Lp N) := by
  unfold Sp
  rw [derivative_sum, Finset.sum_range_succ', Finset.sum_mul]
  have h0 : derivative (C (1 / (Nat.factorial 0 : ℚ)) * Lp N ^ 0) = 0 := by simp
  rw [h0, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul, derivative_pow_succ]
  have hk : (Nat.factorial k : ℚ) ≠ 0 := by positivity
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have e : (1 / (Nat.factorial (k + 1) : ℚ)) * ((k : ℚ) + 1) = 1 / (Nat.factorial k : ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [← e, C_mul]
  ring

lemma key_dvd (n : ℕ) :
    X ^ n ∣ (1 + X) * derivative (Sp (n + 1) (n + 1)) - Sp (n + 1) (n + 1) := by
  obtain ⟨Q, hQ⟩ := X_dvd_Lp (n + 1)
  have h1 := deriv_Sp (n + 1) n
  have h2 := deriv_Lp n
  have h3 : Sp (n + 1) (n + 1) =
      Sp (n + 1) n + C (1 / (Nat.factorial n : ℚ)) * Lp (n + 1) ^ n := by
    unfold Sp
    rw [Finset.sum_range_succ]
  refine ⟨-(Sp (n + 1) n * (-1) ^ n) - C (1 / (Nat.factorial n : ℚ)) * Q ^ n, ?_⟩
  have h4 : (1 + X) * (Sp (n + 1) n * derivative (Lp (n + 1))) =
      Sp (n + 1) n * (1 - (-X) ^ n) := by
    rw [← h2]
    ring
  have h5 : Lp (n + 1) ^ n = X ^ n * Q ^ n := by rw [hQ, mul_pow]
  have h6 : (-X : ℚ[X]) ^ n = (-1) ^ n * X ^ n := neg_pow (X : ℚ[X]) n
  rw [h1, h4, h3, h5, h6]
  ring

lemma coeff_X_mul_deriv (p : ℚ[X]) (j : ℕ) : (X * derivative p).coeff j = p.coeff j * j := by
  cases j with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

lemma recur (n j : ℕ) (hj : j < n) :
    (Sp (n + 1) (n + 1)).coeff (j + 1) * ((j : ℚ) + 1) +
      (Sp (n + 1) (n + 1)).coeff j * (j : ℚ) - (Sp (n + 1) (n + 1)).coeff j = 0 := by
  have h := (X_pow_dvd_iff.1 (key_dvd n)) j hj
  rw [coeff_sub, add_mul, one_mul, coeff_add, coeff_derivative, coeff_X_mul_deriv] at h
  exact h

lemma e0 (n : ℕ) : (Sp (n + 1) (n + 1)).coeff 0 = 1 := by
  have hL : (Lp (n + 1)).coeff 0 = 0 := by
    obtain ⟨Q, hQ⟩ := X_dvd_Lp (n + 1)
    rw [hQ, coeff_X_mul_zero]
  rw [coeff_zero_eq_eval_zero] at hL ⊢
  unfold Sp
  rw [eval_finset_sum, Finset.sum_range_succ']
  simp [hL]

lemma e1 (n : ℕ) (hn : 1 ≤ n) : (Sp (n + 1) (n + 1)).coeff 1 = 1 := by
  have h := recur n 0 (by omega)
  have h0 := e0 n
  norm_num at h
  linarith

lemma e_ge2 (n : ℕ) : ∀ j, 2 ≤ j → j ≤ n → (Sp (n + 1) (n + 1)).coeff j = 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro hn
    have h := recur n 1 (by omega)
    have h1 := e1 n (by omega)
    norm_num at h
    linarith
  | succ j hj ih =>
    intro hn
    have h := recur n j (by omega)
    rw [ih (by omega)] at h
    have hpos : ((j : ℚ) + 1) ≠ 0 := by positivity
    simp only [zero_mul, add_zero, sub_zero] at h
    exact (mul_eq_zero.1 h).resolve_right hpos

lemma main_dvd (n : ℕ) : X ^ (n + 1) ∣ Sp (n + 1) (n + 1) - 1 - X := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_sub, coeff_one, coeff_X]
  rcases d with _ | _ | d
  · simp [e0]
  · simp [e1 n (by omega)]
  · have h := e_ge2 n (d + 1 + 1) (by omega) (by omega)
    simp [h]

lemma aeval_Lp {A : Type} [Ring A] [Algebra ℚ A] (N : ℕ) (u : A) :
    aeval (u - 1) (Lp N) = unipotentLog N u := by
  unfold Lp unipotentLog
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def]

lemma aeval_Sp {A : Type} [Ring A] [Algebra ℚ A] (N : ℕ) (u : A) :
    aeval (u - 1) (Sp N N) = unipotentExp N (unipotentLog N u) 1 := by
  unfold Sp unipotentExp
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, aeval_C, map_pow, aeval_Lp, Algebra.smul_def, one_pow]

end OMA.P_mo_296493

open Polynomial OMA.S_mo_296493 OMA.P_mo_296493 in
/-- Reduce to the polynomial ring: the truncated exponential of the truncated logarithm satisfies (1 + X) E' ≡ E modulo X^(N-1), forcing E ≡ 1 + X modulo X^N; the group law is the exponential addition formula for commuting nilpotents. -/
theorem OMA.solution : type_of% @OMA.S_mo_296493.main := by
  intro A _ _ N u hN hu
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  show unipotentLog (n + 1) u ^ (n + 1) = 0 ∧
    unipotentExp (n + 1) (unipotentLog (n + 1) u) 0 = 1 ∧
    (∀ s t : ℚ, unipotentExp (n + 1) (unipotentLog (n + 1) u) (s + t) =
      unipotentExp (n + 1) (unipotentLog (n + 1) u) s *
        unipotentExp (n + 1) (unipotentLog (n + 1) u) t) ∧
    unipotentExp (n + 1) (unipotentLog (n + 1) u) 1 = u
  have hL : unipotentLog (n + 1) u ^ (n + 1) = 0 := by
    obtain ⟨Q, hQ⟩ := X_dvd_Lp (n + 1)
    rw [← aeval_Lp, ← map_pow, hQ, mul_pow, map_mul, map_pow (aeval (u - 1)) X (n + 1), aeval_X,
      hu, zero_mul]
  have hexp : ∀ t : ℚ, unipotentExp (n + 1) (unipotentLog (n + 1) u) t =
      IsNilpotent.exp (t • unipotentLog (n + 1) u) := by
    intro t
    have h0 : (t • unipotentLog (n + 1) u) ^ (n + 1) = 0 := by rw [_root_.smul_pow, hL, smul_zero]
    rw [IsNilpotent.exp_eq_sum h0]
    unfold unipotentExp
    apply Finset.sum_congr rfl
    intro k _
    rw [_root_.smul_pow, smul_smul]
    congr 1
    ring
  have hnil : ∀ t : ℚ, IsNilpotent (t • unipotentLog (n + 1) u) :=
    fun t => ⟨n + 1, by rw [_root_.smul_pow, hL, smul_zero]⟩
  refine ⟨hL, ?_, ?_, ?_⟩
  · unfold unipotentExp
    rw [Finset.sum_range_succ']
    simp
  · intro s t
    rw [hexp, hexp, hexp, add_smul]
    exact IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)
      (hnil s) (hnil t)
  · rw [← aeval_Sp]
    obtain ⟨Q, hQ⟩ := main_dvd n
    have h1 : Sp (n + 1) (n + 1) = 1 + X + X ^ (n + 1) * Q := by
      rw [← hQ]
      ring
    rw [h1, map_add, map_add, map_one, aeval_X, map_mul, map_pow, aeval_X, hu, zero_mul,
      add_zero]
    abel
