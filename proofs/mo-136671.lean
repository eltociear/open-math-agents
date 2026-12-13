import OMAStatements.S_mo_136671
/-- Complete the square: a·Q = (ax+by)² + (ad-b²)y²; Hadamard square has det (ad-b²)(ad+b²) > 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_136671.main := by
  have key : ∀ a b d : ℝ, OMA.S_mo_136671.IsPD2 a b d ↔ 0 < a ∧ 0 < a * d - b ^ 2 := by
    intro a b d
    constructor
    · intro h
      have ha : 0 < a := by
        have := h 1 0 (Or.inl one_ne_zero)
        nlinarith
      refine ⟨ha, ?_⟩
      have := h b (-a) (Or.inr (neg_ne_zero.mpr ha.ne'))
      have h2 : a * b ^ 2 + 2 * b * b * (-a) + d * (-a) ^ 2 = a * (a * d - b ^ 2) := by ring
      rw [h2] at this
      exact pos_of_mul_pos_right this ha.le
    · rintro ⟨ha, hdet⟩ x y hxy
      have h2 : a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2)
          = (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by ring
      have hpos : 0 < (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by
        rcases eq_or_ne y 0 with hy | hy
        · subst hy
          have hx : x ≠ 0 := by tauto
          have : a * x ≠ 0 := mul_ne_zero ha.ne' hx
          have : 0 < (a * x) ^ 2 := by positivity
          nlinarith
        · have : 0 < y ^ 2 := by positivity
          nlinarith [sq_nonneg (a * x + b * y)]
      rw [← h2] at hpos
      exact pos_of_mul_pos_right hpos ha.le
  refine ⟨key, ?_⟩
  intro a b d h
  obtain ⟨ha, hdet⟩ := (key a b d).1 h
  refine ⟨sq_nonneg _, sq_nonneg _, sq_nonneg _, (key _ _ _).2 ⟨by positivity, ?_⟩⟩
  have : a ^ 2 * d ^ 2 - (b ^ 2) ^ 2 = (a * d - b ^ 2) * (a * d + b ^ 2) := by ring
  rw [this]
  apply mul_pos hdet
  nlinarith [sq_nonneg b]
