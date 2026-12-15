import OMAStatements.S_mo_313775

namespace OMA.P_mo_313775

open OMA.S_mo_313775 WeierstrassCurve

theorem coeffs : EC.a₁ = 0 ∧ EC.a₂ = 0 ∧ EC.a₃ = 0 ∧ EC.a₄ = -2 ∧ EC.a₆ = 0 := by
  simp [EC, E, WeierstrassCurve.baseChange]

theorem torsion_y {x y : ℂ} (h : affineTwoTorsion x y) : y = 0 ∧ x ^ 3 - 2 * x = 0 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coeffs
  obtain ⟨hns, h2⟩ := h
  rw [two_nsmul] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [Affine.Point.neg_some] at h3
  simp only [Affine.Point.some.injEq] at h3
  have hy : y = 0 := by
    have := h3.2
    simp only [Affine.negY, a1, a3, zero_mul, sub_zero] at this
    linear_combination this / 2
  refine ⟨hy, ?_⟩
  have he := ((Affine.nonsingular_iff' x y).1 hns).1
  rw [Affine.equation_iff] at he
  rw [a1, a2, a3, a4, a6, hy] at he
  linear_combination -he

theorem K_form {z : ℂ} (hz : z ∈ K) : ∃ a b : ℚ, z = (a : ℂ) + (b : ℂ) * Complex.I := by
  unfold K at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨0, 1, by simp [hx]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    push_cast
    linear_combination (↑b * ↑d : ℂ) * Complex.I_sq
  | inv x _ hx =>
    obtain ⟨a, b, rfl⟩ := hx
    by_cases hn : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact ⟨0, 0, by simp [ha, hb]⟩
    · refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
      have hn' : ((a : ℂ) + (b : ℂ) * Complex.I) * ((a : ℂ) - (b : ℂ) * Complex.I) =
          ((a ^ 2 + b ^ 2 : ℚ) : ℂ) := by
        push_cast; linear_combination (-(b : ℂ) ^ 2) * Complex.I_sq
      have hc : ((a ^ 2 + b ^ 2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hn
      have hz : ((a : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hn'; exact hc hn'.symm
      apply inv_eq_of_mul_eq_one_right
      have : ((a / (a ^ 2 + b ^ 2) : ℚ) : ℂ) + ((-b / (a ^ 2 + b ^ 2) : ℚ) : ℂ) * Complex.I =
          ((a : ℂ) - (b : ℂ) * Complex.I) / ((a ^ 2 + b ^ 2 : ℚ) : ℂ) := by
        push_cast; ring
      rw [this, mul_div_assoc', hn', div_self hc]

theorem sqrt2_not_mem : ((Real.sqrt 2 : ℝ) : ℂ) ∉ K := by
  intro h
  obtain ⟨a, b, hab⟩ := K_form h
  have hre := congrArg Complex.re hab
  simp at hre
  exact irrational_sqrt_two ⟨a, hre.symm⟩

theorem sqrt2_torsion : affineTwoTorsion ((Real.sqrt 2 : ℝ) : ℂ) 0 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := coeffs
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hns : EC.Nonsingular ((Real.sqrt 2 : ℝ) : ℂ) 0 := by
    rw [Affine.nonsingular_iff', Affine.equation_iff, a1, a2, a3, a4, a6]
    refine ⟨by linear_combination (-((Real.sqrt 2 : ℝ) : ℂ)) * hs, Or.inl ?_⟩
    rw [hs]; norm_num
  classical
  refine ⟨hns, ?_⟩
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, true_and]
  simp [Affine.negY, a1, a3]

end OMA.P_mo_313775

open OMA.S_mo_313775 in
/-- The 2-torsion of y² = x³ - 2x has y = 0 and x ∈ {0, ±√2}, so the Weber values x² ∈ {0, 2}
lie in K = ℚ(i), while √2 lies in the torsion field but not in ℚ(i). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313775.main) := by
  intro h
  have hW : weberField ≤ K := by
    apply sup_le le_rfl
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨x, y, hxy, rfl⟩
    obtain ⟨_, hx⟩ := OMA.P_mo_313775.torsion_y hxy
    have : x ^ 2 = 0 ∨ x ^ 2 = 2 := by
      have : x * (x ^ 2 - 2) = 0 := by linear_combination hx
      rcases mul_eq_zero.1 this with h0 | h0
      · left; rw [h0]; ring
      · right; linear_combination h0
    rcases this with h0 | h0
    · rw [h0]; exact zero_mem K
    · rw [h0]
      have : (2 : ℂ) = algebraMap ℚ ℂ 2 := by simp
      rw [this]; exact K.algebraMap_mem 2
  have hT : ((Real.sqrt 2 : ℝ) : ℂ) ∈ torsionField := by
    apply (le_sup_right : _ ≤ torsionField)
    apply IntermediateField.subset_adjoin
    exact ⟨_, 0, OMA.P_mo_313775.sqrt2_torsion, Or.inl rfl⟩
  rw [h] at hT
  exact OMA.P_mo_313775.sqrt2_not_mem (hW hT)
