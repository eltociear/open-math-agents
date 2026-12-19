import OMAStatements.S_mo_234091
namespace OMA.P_mo_234091
open OMA.S_mo_234091 Complex

noncomputable def f : ℤ →₀ ℂ := Finsupp.single (-1) 1 + Finsupp.single 1 4

theorem hf (j : ℤ) : f j = if j = -1 then 1 else if j = 1 then 4 else 0 := by
  simp only [f, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h1 : j = -1
  · subst h1; norm_num
  · by_cases h2 : j = 1
    · subst h2; norm_num
    · rw [if_neg (Ne.symm h1), if_neg (Ne.symm h2), if_neg h1, if_neg h2]; simp

theorem h0 (k : ℤ) (h : k ≠ -1 ∧ k ≠ 1) : f k = 0 := by
  rw [hf, if_neg h.1, if_neg h.2]

theorem hE : IsNegativeE 1 (1/4) (2 * I) f := by
  refine ⟨by simp [hf], fun j hj => ?_, fun j => ?_⟩
  · apply h0
    constructor <;> intro e <;> subst e <;> norm_num at hj
  · by_cases hj : -3 ≤ j ∧ j ≤ 3
    · obtain ⟨hl, hu⟩ := hj
      interval_cases j <;> simp [hf] <;> field_simp <;> ring_nf
    · have e1 := h0 (-(j - 2)) (by omega)
      have e2 := h0 (2 - j) (by omega)
      have e3 := h0 (-j) (by omega)
      have e4 := h0 j (by omega)
      simp [e2, e3, e4]

end OMA.P_mo_234091

/-- For n = 1, r = 1/4, a = 2i the vector e_{-1} = X⁻¹ + 4X satisfies the eigen-equation but is not symmetric. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234091.main) := by
  intro h
  have hm : ∀ m : ℕ, 0 < m → (1/4 : ℂ) ^ m ≠ 1 := by
    intro m hm e
    have : ‖(1/4 : ℂ) ^ m‖ < 1 := by
      rw [norm_pow]
      apply pow_lt_one₀ <;> norm_num
      omega
    rw [e] at this
    simp at this
  have ha : (2 * Complex.I) ^ 2 = -(((1/4 : ℂ) ^ 1)⁻¹) := by
    rw [mul_pow, Complex.I_sq]; norm_num
  have := (h.2 1 (1/4) (2 * Complex.I) one_pos (by norm_num) hm ha
    OMA.P_mo_234091.f OMA.P_mo_234091.hE).2 1
  rw [OMA.P_mo_234091.hf, OMA.P_mo_234091.hf] at this
  norm_num at this
