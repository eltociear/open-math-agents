import OMAStatements.S_mo_437781
import Mathlib

namespace OMA.P_mo_437781

lemma pow_sub_pow_le {A : Type} [NormedRing A] [NormOneClass A] (x y : A) (M : ℝ)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * ‖x - y‖ * M ^ n := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) =
        x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y := by
      rw [pow_succ x (n + 1), pow_succ y (n + 1)]
      simp only [mul_sub, sub_mul]
      abel
    rw [e]
    have h1 : ‖x ^ (n + 1) * (x - y)‖ ≤ M ^ (n + 1) * ‖x - y‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le x (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg x) hx _)) (norm_nonneg _))
    have h2 : ‖(x ^ (n + 1) - y ^ (n + 1)) * y‖ ≤ (((n : ℝ) + 1) * ‖x - y‖ * M ^ n) * M :=
      (norm_mul_le _ _).trans (mul_le_mul ih hy (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by positivity) (norm_nonneg _)) (pow_nonneg hM n)))
    calc ‖x ^ (n + 1) * (x - y) + (x ^ (n + 1) - y ^ (n + 1)) * y‖
        ≤ ‖x ^ (n + 1) * (x - y)‖ + ‖(x ^ (n + 1) - y ^ (n + 1)) * y‖ := norm_add_le _ _
      _ ≤ M ^ (n + 1) * ‖x - y‖ + (((n : ℝ) + 1) * ‖x - y‖ * M ^ n) * M := add_le_add h1 h2
      _ = (((n + 1 : ℕ) : ℝ) + 1) * ‖x - y‖ * M ^ (n + 1) := by
        push_cast
        ring

lemma norm_exp_le {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (x : A) : ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have h := congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := A)) x
  rw [h]
  have hs : HasSum (fun n : ℕ => ‖x‖ ^ n / (n.factorial : ℝ)) (Real.exp ‖x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖x‖
  refine tsum_of_norm_bounded hs (fun n => ?_)
  rw [norm_smul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

end OMA.P_mo_437781

open Filter Topology OMA.P_mo_437781 in
/-- Telescoping gives ‖gⁿ - eⁿ‖ ≤ n ‖g - e‖ Mⁿ⁻¹ with M = exp(K/n) bounding both norms, so the error is at most C t² exp(K) / n, which tends to zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_437781.main := by
  intro A _ _ _ _ a g hg t
  obtain ⟨δ, hδ, C, hC, hbound⟩ := hg
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |t| * ‖a‖ + C * t ^ 2 := ⟨_, rfl⟩
  have hCt : 0 ≤ C * t ^ 2 := mul_nonneg hC (sq_nonneg t)
  have hK0 : 0 ≤ K := by
    rw [hK]
    have := mul_nonneg (abs_nonneg t) (norm_nonneg a)
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (C * t ^ 2 * Real.exp K) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (Nat.ceil (|t| / δ) + 1)] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hceil : |t| / δ ≤ ((m + 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (|t| / δ)
    have h2 : ((Nat.ceil (|t| / δ) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (|t| / δ) ≤ m + 1)
    linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = t / ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hε]
  have hεabs : |ε| = |t| / ((m + 1 : ℕ) : ℝ) := by
    rw [hε, abs_div, abs_of_pos hnpos]
  have hεδ : |ε| ≤ δ := by
    rw [hεabs, div_le_iff₀ hnpos]
    rw [div_le_iff₀ hδ] at hceil
    linarith
  have hd := hbound ε hεδ
  have hexp : NormedSpace.exp (t • a) = NormedSpace.exp (ε • a) ^ (m + 1) := by
    rw [← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hε]
    congr 1
    field_simp
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = |t| * ‖a‖ / ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = C * t ^ 2 / ((m + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact div_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg a)) hnpos.le
  have hv0 : 0 ≤ v := by
    rw [hv]
    exact div_nonneg hCt hnpos.le
  have hKuv : K / ((m + 1 : ℕ) : ℝ) = u + v := by
    rw [hK, hu, hv, add_div]
  have hnormε : ‖ε • a‖ = u := by
    rw [norm_smul, Real.norm_eq_abs, hεabs, hu]
    ring
  have hCε : C * ε ^ 2 ≤ v := by
    have e1 : C * ε ^ 2 = v / ((m + 1 : ℕ) : ℝ) := by
      rw [hε, hv]
      field_simp
    rw [e1]
    exact div_le_self hv0 hn1
  have hu1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
  have hv1 : v + 1 ≤ Real.exp v := Real.add_one_le_exp v
  have huv : Real.exp u + v ≤ Real.exp (u + v) := by
    rw [Real.exp_add]
    nlinarith [mul_nonneg (Real.exp_pos u).le (sub_nonneg.2 hv1),
      mul_nonneg (sub_nonneg.2 hu1) hv0]
  have he : ‖NormedSpace.exp (ε • a)‖ ≤ Real.exp (K / ((m + 1 : ℕ) : ℝ)) := by
    have h1 := norm_exp_le (ε • a)
    rw [hnormε] at h1
    rw [hKuv]
    linarith
  have hgM : ‖g ε‖ ≤ Real.exp (K / ((m + 1 : ℕ) : ℝ)) := by
    have h1 := norm_exp_le (ε • a)
    rw [hnormε] at h1
    have h2 : ‖g ε‖ ≤ ‖NormedSpace.exp (ε • a)‖ + ‖g ε - NormedSpace.exp (ε • a)‖ := by
      have h3 := norm_add_le (NormedSpace.exp (ε • a)) (g ε - NormedSpace.exp (ε • a))
      rwa [add_sub_cancel] at h3
    rw [hKuv]
    linarith
  have hMpow : Real.exp (K / ((m + 1 : ℕ) : ℝ)) ^ m ≤ Real.exp K := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    rw [← mul_div_assoc, div_le_iff₀ hnpos]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hmain := pow_sub_pow_le (g ε) (NormedSpace.exp (ε • a)) _ hgM he m
  rw [hexp]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  calc ‖g ε ^ (m + 1) - NormedSpace.exp (ε • a) ^ (m + 1)‖
      ≤ ((m : ℝ) + 1) * ‖g ε - NormedSpace.exp (ε • a)‖ *
          Real.exp (K / ((m + 1 : ℕ) : ℝ)) ^ m := hmain
    _ ≤ ((m : ℝ) + 1) * (C * ε ^ 2) * Real.exp K :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd hm0) hMpow (pow_nonneg (Real.exp_pos _).le _)
          (mul_nonneg hm0 (mul_nonneg hC (sq_nonneg ε)))
    _ = C * t ^ 2 * Real.exp K / ((m + 1 : ℕ) : ℝ) := by
        rw [hε]
        push_cast
        field_simp
