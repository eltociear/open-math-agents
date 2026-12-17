import OMAStatements.S_mo_254325

namespace OMA.P_mo_254325
open MvPowerSeries OMA.S_mo_254325

theorem xy_eq {k : Type} [Field k] (b : k) :
    coordinate b 0 * coordinate b 1 =
      Ideal.Quotient.mk (nodeIdeal b) (C (parameter b)) := by
  have hm : relation b ∈ nodeIdeal b := Ideal.subset_span rfl
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [relation, map_sub, sub_eq_zero] at h
  simpa [coordinate, map_mul] using h

theorem b_eq_zero {k : Type} [Field k] (a₁ b : k)
    (atFirst : Node b →ₐ[DualNumber k] Node a₁)
    (firstLocal : (residue a₁).comp atFirst.toRingHom = residue b)
    (firstBranch : atFirst (coordinate b 1) ∈ Ideal.span {epsilon a₁}) : b = 0 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp firstBranch
  obtain ⟨X', hX'⟩ := Ideal.Quotient.mk_surjective (atFirst (coordinate b 0))
  obtain ⟨W, hW⟩ := Ideal.Quotient.mk_surjective w
  have hres : (constantCoeff X').fst = 0 := by
    have h1 := congrArg (fun f => f (coordinate b 0)) firstLocal
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h1
    rw [← hX'] at h1
    simpa [residue, seriesResidue, coordinate] using h1
  have hprod : atFirst (coordinate b 0 * coordinate b 1) =
      Ideal.Quotient.mk (nodeIdeal a₁) (C (parameter b)) := by
    rw [xy_eq]
    have := atFirst.commutes (parameter b)
    exact this
  rw [map_mul, ← hX', ← hw, ← hW] at hprod
  have hq : Ideal.Quotient.mk (nodeIdeal a₁) (X' * (W * C (DualNumber.eps : DualNumber k))) =
      Ideal.Quotient.mk (nodeIdeal a₁) (C (parameter b)) := by
    rw [← hprod]; simp [epsilon, baseScalar, map_mul]
  rw [Ideal.Quotient.eq] at hq
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hq
  -- constant coefficient
  have h0 := congrArg constantCoeff hr
  -- coefficient at (1,1)
  have h1 := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) hr
  have hXX : (X 0 * X 1 : Series k) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, mul_one]
  have hne : (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ 0 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  have hc : (coeff (Finsupp.single 0 1 + Finsupp.single 1 1) (r * X 0 * X 1)) = constantCoeff r := by
    rw [mul_assoc, hXX]
    have := coeff_add_mul_monomial (0 : Fin 2 →₀ ℕ) (Finsupp.single 0 1 + Finsupp.single 1 1) r (1 : DualNumber k)
    rw [zero_add] at this
    rw [this, mul_one, coeff_zero_eq_constantCoeff_apply]
  simp only [relation, mul_sub, map_sub, coeff_mul_C, ← mul_assoc, hc] at h1
  rw [coeff_C, if_neg hne] at h1
  have hfst := congrArg TrivSqZeroExt.fst h1
  simp only [DualNumber.eps, parameter, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_zero, mul_zero, sub_zero, zero_sub] at hfst
  simp only [relation, mul_sub, map_sub, map_mul, constantCoeff_X, constantCoeff_C] at h0
  have hsnd := congrArg TrivSqZeroExt.snd h0
  simp only [DualNumber.eps, parameter, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_sub, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_zero, TrivSqZeroExt.fst_zero, hres, hfst] at hsnd
  simp at hsnd
  linear_combination hsnd
end OMA.P_mo_254325

/-- The ε-branch condition at the first node forces b = 0 (compare constant and xy coefficients), so the target ring is literally Node 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_254325.main := by
  intro k _ a₁ a₂ b atFirst atSecond firstLocal secondLocal firstBranch secondBranch
  obtain rfl := OMA.P_mo_254325.b_eq_zero a₁ b atFirst firstLocal firstBranch
  exact ⟨AlgEquiv.refl⟩
