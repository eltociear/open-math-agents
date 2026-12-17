import OMAStatements.S_mo_268524

namespace OMA.P_mo_268524

open OMA.S_mo_268524

theorem weight_nonneg (c : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    0 ≤ (Finsupp.weight weight c).1 ∧ 0 ≤ (Finsupp.weight weight c).2 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add]
    exact ⟨by simp only [Prod.fst_add]; linarith [hf.1, hg.1],
      by simp only [Prod.snd_add]; linarith [hf.2, hg.2]⟩
  | single i n =>
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
    rcases i with i | i <;> simp [weight]

theorem hasSection_nonneg {d : Bidegree} (h : hasSection d) : 0 ≤ d.1 ∧ 0 ≤ d.2 := by
  obtain ⟨p, hp, hw⟩ := h
  obtain ⟨c, hc⟩ := MvPolynomial.ne_zero_iff.mp hp
  rw [← hw hc]
  exact weight_nonneg c

end OMA.P_mo_268524

/-- A = (1,-1), B = (0,0): sections exist only in nonnegative bidegrees, so every subsheaf
  degree D ≤ A or D ≤ B makes 2D - A - B have a negative entry, but D = A violates Mumford. -/
theorem OMA.solution : type_of% @OMA.S_mo_268524.main := by
  refine ⟨(1, -1), (0, 0), ?_, ?_⟩
  · intro D hD n hn hs
    have h := OMA.P_mo_268524.hasSection_nonneg hs
    rcases hD with hD | hD
    · have h2 := OMA.P_mo_268524.hasSection_nonneg hD
      simp at h h2
      have : (0 : ℤ) < n := by exact_mod_cast hn
      nlinarith [h.2]
    · have h2 := OMA.P_mo_268524.hasSection_nonneg hD
      simp at h h2
      have : (0 : ℤ) < n := by exact_mod_cast hn
      nlinarith [h.1]
  · intro hm
    have := hm (1, -1) (Or.inl ⟨1, one_ne_zero, by
      rw [sub_self]; exact MvPolynomial.isWeightedHomogeneous_one _ _⟩)
    simp [OMA.S_mo_268524.degree] at this
