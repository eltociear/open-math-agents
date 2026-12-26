import OMAStatements.S_mo_139401
/-- Characterize via x=√d,y=√a test points and (√a x-√d y)^2; cone closure and diagonal Riccati by direct computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_139401.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b d
    constructor
    · intro h
      have ha : 0 ≤ a := by have := h 1 0 zero_le_one le_rfl; nlinarith
      have hd : 0 ≤ d := by have := h 0 1 le_rfl zero_le_one; nlinarith
      refine ⟨ha, hd, ?_⟩
      by_contra hb
      push Not at hb
      have hs : 0 ≤ Real.sqrt (a * d) := Real.sqrt_nonneg _
      have hb0 : b < 0 := by linarith
      rcases ha.lt_or_eq with ha' | ha'
      · rcases hd.lt_or_eq with hd' | hd'
        · have e1 := Real.sq_sqrt ha
          have e2 := Real.sq_sqrt hd
          have e3 : Real.sqrt (a * d) = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha d
          have hpos : 0 < Real.sqrt (a * d) := Real.sqrt_pos.mpr (mul_pos ha' hd')
          have := h (Real.sqrt d) (Real.sqrt a) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have key : a * Real.sqrt d ^ 2 + 2 * b * Real.sqrt d * Real.sqrt a + d * Real.sqrt a ^ 2
              = 2 * Real.sqrt (a * d) * (Real.sqrt (a * d) + b) := by
            rw [e1, e2, e3]; nlinarith [e1, e2]
          rw [key] at this
          nlinarith
        · subst hd'
          have := h 1 ((a + 1) / (-2 * b)) zero_le_one (div_nonneg (by linarith) (by linarith))
          have hne : b ≠ 0 := by linarith
          have : 2 * b * 1 * ((a + 1) / (-2 * b)) = -(a + 1) := by field_simp
          nlinarith
      · subst ha'
        have := h ((d + 1) / (-2 * b)) 1 (div_nonneg (by linarith) (by linarith)) zero_le_one
        have hne : b ≠ 0 := by linarith
        have : 2 * b * ((d + 1) / (-2 * b)) * 1 = -(d + 1) := by field_simp
        nlinarith
    · rintro ⟨ha, hd, hb⟩ x y hx hy
      have e1 := Real.sq_sqrt ha
      have e2 := Real.sq_sqrt hd
      have e3 : Real.sqrt (a * d) = Real.sqrt a * Real.sqrt d := Real.sqrt_mul ha d
      rw [e3] at hb
      nlinarith [mul_nonneg hb (mul_nonneg hx hy), sq_nonneg (Real.sqrt a * x - Real.sqrt d * y)]
  · intro a₁ b₁ d₁ a₂ b₂ d₂ t h1 h2 ht
    refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_⟩
    · have := h1 x y hx hy; have := h2 x y hx hy; nlinarith
    · have := h1 x y hx hy
      have := mul_nonneg ht this
      nlinarith
  · intro a₁ a₂ b₁ b₂ h1 h2 h3 h4
    simp only
    refine ⟨fun x y hx hy => ?_, ?_⟩
    · have := Real.sqrt_nonneg (a₁ * b₁); have := Real.sqrt_nonneg (a₂ * b₂)
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a₁ * b₁)) (sq_nonneg x),
        mul_nonneg (Real.sqrt_nonneg (a₂ * b₂)) (sq_nonneg y)]
    · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have := Real.mul_self_sqrt (mul_pos h1 h3).le
        field_simp
        nlinarith [this]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        have := Real.mul_self_sqrt (mul_pos h2 h4).le
        field_simp
        nlinarith [this]
