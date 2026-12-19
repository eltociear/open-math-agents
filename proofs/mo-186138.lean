import OMAStatements.S_mo_186138

namespace OMA.P_mo_186138
open LaurentPolynomial

theorem cL_nat {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [coeff_toLaurent]
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ n

theorem cL_neg {K : Type} [Field K] (p : Polynomial K) (m : ℤ) (hm : m < 0) :
    (Polynomial.toLaurent p).coeff m = 0 := by
  rw [coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  simp only [Nat.castEmbedding_apply] at hk
  omega

theorem dual {K : Type} [Field K] (a b : Polynomial K)
    (h : OMA.S_mo_186138.DualPair a b) : a = 0 ∧ b = 0 := by
  unfold OMA.S_mo_186138.DualPair at h
  have h' : Polynomial.toLaurent (a * Polynomial.X) = invert (Polynomial.toLaurent b) := by
    rw [map_mul, Polynomial.toLaurent_X, h, mul_T_assoc]; simp [T_zero]
  have ha : a = 0 := by
    ext n
    have := congrArg (fun f : K[T;T⁻¹] => f.coeff ((n + 1 : ℕ) : ℤ)) h'
    simp only [invert_apply] at this
    rw [cL_nat, Polynomial.coeff_mul_X, cL_neg _ _ (by omega)] at this
    simpa using this
  refine ⟨ha, ?_⟩
  rw [ha, zero_mul, map_zero] at h'
  have h2 : Polynomial.toLaurent b = 0 := by
    have := congrArg invert h'
    simpa [involutive_invert b.toLaurent] using this.symm
  exact Polynomial.toLaurent_injective (by rw [h2, map_zero])

end OMA.P_mo_186138

open LaurentPolynomial in
/-- Witnesses (1, X) and (X, 1) give unimodular global sections of O(1)⊕O(1); a dual pair needs
nonnegative-degree terms to equal negative-degree terms, so it vanishes. -/
theorem OMA.solution : type_of% @OMA.S_mo_186138.main := by
  intro K _
  refine ⟨⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩⟩,
    OMA.P_mo_186138.dual, ?_⟩
  · unfold OMA.S_mo_186138.SectionPair; simp [Polynomial.toLaurent_X]
  · unfold OMA.S_mo_186138.SectionPair
    rw [Polynomial.toLaurent_X, map_one, map_one, ← T_add]; norm_num [T_zero]
  · rintro ⟨a, b, c, d, h1, h2, ⟨x, y, hxy⟩, -⟩
    rw [(OMA.P_mo_186138.dual a c h1).1, (OMA.P_mo_186138.dual b d h2).1] at hxy
    simp at hxy
