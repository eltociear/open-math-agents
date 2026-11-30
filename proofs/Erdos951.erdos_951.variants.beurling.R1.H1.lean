import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R1

-- Credit: @eltociear
-- Suppose a ≠ the primes. The hypothesis gives m > 0 and infinitely many n with
-- log₂ n < |N(n) - n| · m, where N(n) counts Beurling integers ≤ n. The o(log) assumption with
-- ε = 1/(2m) gives eventually |N(n) - n| ≤ log n / (2m). Since log n < (log₂ n + 1) · log 2 < log₂ n + 1,
-- this forces log n < log n / 2, impossible for n ≥ 2.

open Filter in
theorem OMA.solution : OMA.R_Erdos951_erdos_951_variants_beurling_R1.H1 := by
  intro H a ha hlo
  by_contra hne
  have hex : ∃ i, a i ≠ (Nat.nth Nat.Prime i : ℝ) := by
    by_contra h
    push_neg at h
    exact hne (funext fun i => h i)
  have ha' : 1 < a 0 ∧ StrictMono a ∧ Tendsto a atTop atTop := ha
  obtain ⟨h1, hmono, htend⟩ := ha'
  have hub : ∀ M : ℕ, ∃ i, (M : ℝ) < a i := fun M => (htend.eventually_gt_atTop (M : ℝ)).exists
  obtain ⟨m, hm, hinf⟩ := H a h1 hmono hub hex
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hε : (0 : ℝ) < 1 / (2 * m) := by positivity
  have hev := tendsto_natCast_atTop_atTop.eventually (hlo.def hε)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, hlt⟩ := hinf (max N0 2)
  have hb := hN0 n (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set c := {k : ℕ →₀ ℕ | beurlingInteger a k ≤ (n : ℝ)}.ncard with hc
  set A := Int.natAbs ((c : ℤ) - (n : ℤ)) with hA
  have hAR : (A : ℝ) = |(c : ℝ) - (n : ℝ)| := by
    rw [hA, Nat.cast_natAbs]
    push_cast
    rfl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogpos, ← hAR] at hb
  have hL : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ (A : ℝ) * m := by exact_mod_cast hlt
  have hpow : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog2 : Real.log n < ((Nat.log 2 n : ℕ) + 1 : ℝ) * Real.log 2 := by
    have := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow] at this
    push_cast at this ⊢
    linarith
  have hl2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have step1 : Real.log n < (A : ℝ) * m := by nlinarith
  have step2 : (A : ℝ) * m ≤ Real.log n / 2 := by
    have := mul_le_mul_of_nonneg_right hb hmR.le
    calc (A : ℝ) * m ≤ 1 / (2 * m) * Real.log n * m := this
      _ = Real.log n / 2 := by field_simp
  linarith
