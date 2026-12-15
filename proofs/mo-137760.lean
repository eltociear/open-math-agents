import OMAStatements.S_mo_137760

namespace OMA.P_mo_137760

def oneBox : YoungDiagram where
  cells := {(0, 0)}
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hb ⊢
    subst hb
    obtain ⟨h1, h2⟩ := hab
    ext <;> simp_all

lemma mem_oneBox (c : ℕ × ℕ) : c ∈ oneBox ↔ c = (0, 0) := by
  rw [← YoungDiagram.mem_cells]; simp [oneBox]

lemma rowLen0 : oneBox.rowLen 0 = 1 := by
  have h1 : (0, 0) ∈ oneBox := (mem_oneBox _).2 rfl
  have h2 : (0, 1) ∉ oneBox := by rw [mem_oneBox]; simp
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  omega

lemma colLen0 : oneBox.colLen 0 = 1 := by
  have h1 : (0, 0) ∈ oneBox := (mem_oneBox _).2 rfl
  have h2 : (1, 0) ∉ oneBox := by rw [mem_oneBox]; simp
  rw [YoungDiagram.mem_iff_lt_colLen] at h1 h2
  omega

end OMA.P_mo_137760

open OMA.P_mo_137760 in
/-- The one-box diagram with E₁ = 1, E₂ = 0 gives -1 - e⁻¹ on the left but -(e + 1) on the right. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137760.main) := by
  intro h
  have hc : oneBox.cells = {(0, 0)} := rfl
  have := h oneBox (by rw [hc]; simp) 1 0
  rw [hc] at this
  simp only [Finset.sum_singleton, OMA.S_mo_137760.boxWeight, OMA.S_mo_137760.arm,
    OMA.S_mo_137760.leg, rowLen0, colLen0] at this
  norm_num at this
  have h2 : Complex.exp (-1) = Complex.exp 1 := by linear_combination (-1 : ℂ) * this
  have e1 : Complex.exp (-1) = ((Real.exp (-1) : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; push_cast; rfl
  have e2 : Complex.exp 1 = ((Real.exp 1 : ℝ) : ℂ) := by rw [Complex.ofReal_exp]; push_cast; rfl
  rw [e1, e2] at h2
  have h3 := Real.exp_injective (Complex.ofReal_injective h2)
  norm_num at h3
