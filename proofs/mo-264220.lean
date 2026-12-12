import OMAStatements.S_mo_264220
import Mathlib.Tactic.LinearCombination
/-- Apply the functional equation twice at a point where Λ is nonzero to get ω * conj ω = 1, resp. ω ^ 2 = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_264220.main := by
  intro Λ ω ⟨s₀, hs₀⟩
  constructor
  · intro h
    have h1 := h s₀
    have h2 := h (1 - starRingEnd ℂ s₀)
    have e : (1 - starRingEnd ℂ (1 - starRingEnd ℂ s₀)) = s₀ := by simp
    rw [e] at h2
    rw [h2] at h1
    simp only [map_mul, Complex.conj_conj] at h1
    have h3 : (ω * starRingEnd ℂ ω - 1) * Λ s₀ = 0 := by linear_combination -h1
    have h4 : ω * starRingEnd ℂ ω = 1 := by
      rcases mul_eq_zero.mp h3 with h | h
      · linear_combination h
      · exact absurd h hs₀
    rw [Complex.mul_conj] at h4
    have h5 : Complex.normSq ω = 1 := by exact_mod_cast h4
    rw [Complex.normSq_eq_norm_sq] at h5
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) two_ne_zero).mp h5
  · intro h
    have h1 := h s₀
    have h2 := h (1 - s₀)
    rw [sub_sub_cancel] at h2
    rw [h1] at h2
    have h3 : (ω - 1) * (ω + 1) * Λ s₀ = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; linear_combination h
      · right; linear_combination h
    · exact absurd h hs₀
