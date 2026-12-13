import OMAStatements.S_mo_263082
import Mathlib

open OMA.S_mo_263082 in
/-- The admissible set shrinks when Ω grows, so the infimum energy grows (bounded below by c > 0); capacity is its inverse; the integrand bound is a product of two quotient bounds. -/
theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  refine ⟨?_, ?_⟩
  · intro M E supp A Ω Ω' c hsub hc hne hlb
    obtain ⟨μ₁, μ₂, h1, h2⟩ := hne
    have hmono : condenserEnergy E supp A Ωᶜ ≤ condenserEnergy E supp A Ω'ᶜ := by
      unfold condenserEnergy
      apply csInf_le_csInf
      · exact ⟨c, by rintro e ⟨m1, m2, a1, a2, rfl⟩; exact hlb m1 m2 a1 a2⟩
      · exact ⟨_, μ₁, μ₂, h1, h2, rfl⟩
      · rintro e ⟨m1, m2, a1, a2, rfl⟩
        exact ⟨m1, m2, a1, a2.trans (Set.compl_subset_compl.2 hsub), rfl⟩
    have hpos : 0 < condenserEnergy E supp A Ωᶜ := by
      unfold condenserEnergy
      refine lt_of_lt_of_le hc (le_csInf
        ⟨_, μ₁, μ₂, h1, h2.trans (Set.compl_subset_compl.2 hsub), rfl⟩ ?_)
      rintro e ⟨m1, m2, a1, a2, rfl⟩
      exact hlb m1 m2 a1 a2
    refine ⟨hmono, ?_, ?_⟩
    · unfold condenserCap
      exact inv_anti₀ hpos hmono
    · unfold condenserCap
      rw [Real.exp_le_exp]
      simp only [neg_div, one_div, inv_inv]
      linarith
  · intro n a b f z w M_A m M_f δ h1 hm h2 h3 hδ h4
    rw [norm_mul, norm_div, norm_div]
    have hMf : 0 ≤ M_f := (norm_nonneg _).trans h3
    have hMA : 0 ≤ M_A := (norm_nonneg _).trans h1
    have e1 : ‖nodalRat a b z‖ / ‖nodalRat a b w‖ ≤ M_A / m := div_le_div₀ hMA h1 hm h2
    have e2 : ‖f w‖ / ‖w - z‖ ≤ M_f / δ := div_le_div₀ hMf h3 hδ h4
    calc ‖nodalRat a b z‖ / ‖nodalRat a b w‖ * (‖f w‖ / ‖w - z‖)
        ≤ (M_A / m) * (M_f / δ) := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = (M_f / δ) * (M_A / m) := by ring
