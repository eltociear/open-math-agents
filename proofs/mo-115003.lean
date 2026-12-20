import OMAStatements.S_mo_115003
/-- Induct for the bound `|a n| ≤ rⁿ|a 0|`, then squeeze with `rⁿ → 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_115003.main := by
  intro a r h0 h1 h
  have hb : ∀ n, |a n| ≤ r ^ n * |a 0| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc |a (n+1)| ≤ r * |a n| := h n
        _ ≤ r * (r ^ n * |a 0|) := mul_le_mul_of_nonneg_left ih h0
        _ = r ^ (n+1) * |a 0| := by ring
  refine ⟨hb, ?_⟩
  have ht : Filter.Tendsto (fun n => r ^ n * |a 0|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (|a 0|)
  exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hb n) ht
