import OMAStatements.S_mo_312891

/-- Integrate the Harnack bound with t = 1/e_k, s = π² and compare with the first k+1 heat-trace terms. -/
theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e hd hK hint hhar hdiag hmono he0 he1 k hk
  have hek : 0 < e k := lt_of_lt_of_le he1 (hmono hk)
  set t : ℝ := 1 / e k with ht_def
  set s : ℝ := Real.pi ^ 2 with hs_def
  have ht : 0 < t := by positivity
  have hs : 0 < s := by positivity
  set C : ℝ := Real.sqrt ((1 + s / t) ^ n) * Real.exp (Real.pi ^ 2 / (4 * s)) with hC
  have hstep : ∀ x, K t x x ≤ C := by
    intro x
    have hpt : ∀ y, K t x x ≤ C * K (t + s) x y := by
      intro y
      refine (hhar t s ht hs x y).trans ?_
      apply mul_le_mul_of_nonneg_right _ (hK _ (by positivity) x y)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.2
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ dist_nonneg (hd x y) 2
    have h1 : (∫ y, K t x x ∂μ) ≤ ∫ y, C * K (t + s) x y ∂μ :=
      MeasureTheory.integral_mono (MeasureTheory.integrable_const _) ((hint (t + s) (by positivity) x).1.const_mul C) hpt
    rw [MeasureTheory.integral_const_mul, (hint (t + s) (by positivity) x).2] at h1
    simpa using h1
  have hB : (∫ x, K t x x ∂μ) ≤ C := by
    have := MeasureTheory.integral_mono (hdiag t ht).1 (MeasureTheory.integrable_const C) hstep
    simpa using this
  have hsum := sum_le_hasSum (Finset.range (k + 1)) (fun j _ => (Real.exp_pos _).le) (hdiag t ht).2
  have hlow : ((k : ℝ) + 1) * Real.exp (-(t * e k)) ≤
      ∑ j ∈ Finset.range (k + 1), Real.exp (-(t * e j)) := by
    have : ∀ j ∈ Finset.range (k + 1), Real.exp (-(t * e k)) ≤ Real.exp (-(t * e j)) := by
      intro j hj
      apply Real.exp_le_exp.2
      have : e j ≤ e k := hmono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      nlinarith
    have := Finset.card_nsmul_le_sum _ _ _ this
    simpa [nsmul_eq_mul] using this
  have hte : t * e k = 1 := by rw [ht_def]; field_simp
  have hst : 1 + s / t = 1 + Real.pi ^ 2 * e k := by rw [ht_def, hs_def]; field_simp
  have hq : Real.pi ^ 2 / (4 * s) = 1 / 4 := by rw [hs_def]; field_simp
  rw [hte] at hlow
  rw [hst, hq] at hC
  have hmain : ((k : ℝ) + 1) * Real.exp (-1) ≤ C := hlow.trans (hsum.trans hB)
  have hX : 0 ≤ (1 + Real.pi ^ 2 * e k) ^ n := by positivity
  have h2 : ((k : ℝ) + 1) ≤ Real.sqrt ((1 + Real.pi ^ 2 * e k) ^ n) * Real.exp (5 / 4) := by
    have h3 : ((k : ℝ) + 1) = ((k : ℝ) + 1) * Real.exp (-1) * Real.exp 1 := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [h3]
    have h4 : Real.exp (5 / 4) = Real.exp (1 / 4) * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h4, ← mul_assoc, ← hC]
    exact mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
  have h5 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow, Real.sq_sqrt hX, ← Real.exp_nat_mul] at h5
  refine le_of_le_of_eq h5 ?_
  rw [hs_def, show ((2 : ℕ) : ℝ) * (5 / 4) = 5 / 2 by norm_num, mul_comm]
