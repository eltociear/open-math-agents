import OMAStatements.S_mo_343798

namespace OMA.P_mo_343798
open OMA.S_mo_343798

theorem J4_t : J4.transpose = -J4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J4]

theorem J4_sq : J4 * J4 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

theorem J4_gsp : isGSp4 J4 1 := by
  unfold isGSp4; rw [J4_t]; ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four]

theorem diag_gsp (t₁ t₂ ν : ℂ) (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) : isGSp4 (gsp4Diag t₁ t₂ ν) ν := by
  unfold isGSp4 gsp4Diag; ext i j
  fin_cases i <;> fin_cases j <;> simp [J4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    field_simp

theorem basis_mem (k : Fin 5) : stdBasisVec k ∈ stdSpace := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [stdBasisVec]
  · fin_cases k <;> simp [stdBasisVec, J4, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]

theorem preserves (g : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂ) (hg : isGSp4 g ν)
    (X : Matrix (Fin 4) (Fin 4) ℂ) (hX : X ∈ stdSpace) : stdAction g ν X ∈ stdSpace := by
  obtain ⟨h1, h2⟩ := hX
  refine ⟨?_, ?_⟩
  · simp only [stdAction, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, h1]
    simp [Matrix.mul_assoc]
  · unfold stdAction
    rw [Matrix.mul_smul, Matrix.trace_smul]
    have : Matrix.trace (J4 * (g * X * g.transpose)) = ν * Matrix.trace (J4 * X) := by
      rw [show J4 * (g * X * g.transpose) = (J4 * g * X) * g.transpose by
        simp [Matrix.mul_assoc], Matrix.trace_mul_comm]
      have : g.transpose * (J4 * g * X) = (g.transpose * J4 * g) * X := by simp [Matrix.mul_assoc]
      rw [this, hg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [this, h2]; simp

noncomputable def eqv : stdSpace ≃ₗ[ℂ] (Fin 5 → ℂ) where
  toFun X := ![X.1 0 2, X.1 0 1, X.1 2 3, X.1 0 3, X.1 1 2]
  invFun c := ⟨∑ k, c k • stdBasisVec k,
    Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (basis_mem k))⟩
  map_add' X Y := by ext k; fin_cases k <;> simp
  map_smul' a X := by ext k; fin_cases k <;> simp
  left_inv X := by
    obtain ⟨X, h1, h2⟩ := X
    apply Subtype.ext
    have h := fun i j => congrFun (congrFun h1 i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four, J4] at h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, stdBasisVec] <;>
      first
      | linear_combination (h 0 0) / 2
      | linear_combination -(h 0 0) / 2
      | linear_combination (h 1 1) / 2
      | linear_combination -(h 1 1) / 2
      | linear_combination (h 2 2) / 2
      | linear_combination -(h 2 2) / 2
      | linear_combination (h 3 3) / 2
      | linear_combination -(h 3 3) / 2
      | linear_combination h 0 1
      | linear_combination -h 0 1
      | linear_combination h 0 2
      | linear_combination -h 0 2
      | linear_combination h 0 3
      | linear_combination -h 0 3
      | linear_combination h 1 0
      | linear_combination -h 1 0
      | linear_combination h 1 2
      | linear_combination -h 1 2
      | linear_combination h 1 3
      | linear_combination -h 1 3
      | linear_combination h 2 0
      | linear_combination -h 2 0
      | linear_combination h 2 1
      | linear_combination -h 2 1
      | linear_combination h 2 3
      | linear_combination -h 2 3
      | linear_combination h 3 0
      | linear_combination -h 3 0
      | linear_combination h 3 1
      | linear_combination -h 3 1
      | linear_combination h 3 2
      | linear_combination -h 3 2
      | linear_combination (h2 - h 0 2 - h 1 3) / 2
      | linear_combination -(h2 - h 0 2 - h 1 3) / 2
      | linear_combination (h2 - h 0 2 - h 1 3) / 2 + h 1 3
      | linear_combination -(h2 - h 0 2 - h 1 3) / 2 - h 1 3
  right_inv c := by
    ext k; fin_cases k <;> simp [Fin.sum_univ_five, stdBasisVec]


theorem finrank5 : Module.finrank ℂ stdSpace = 5 := by
  rw [eqv.finrank_eq]; simp

open Complex in
theorem gne (s c : ℂ) (hs : 0 < s.re) (hc : 0 ≤ c.re) : Gammaℝ (s + c) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re]; linarith)

open Complex in
theorem hinv (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Differentiable ℂ (fun s => (Gammaℝ (f s))⁻¹) :=
  differentiable_Gammaℝ_inv.comp hf

open Complex in
theorem lpart (k₁ k₂ : ℕ) (h2 : 2 ≤ k₂) (h12 : k₂ ≤ k₁) :
      (∀ s : ℂ, spinLFactor k₁ k₂ s =
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1) *
        (Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2) *
         Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1))) ∧
      (∀ s : ℂ, stdLFactor k₁ k₂ s =
        Complex.Gammaℝ s *
        (Complex.Gammaℝ (s + (k₁ : ℂ) - 1) * Complex.Gammaℝ (s + (k₁ : ℂ) - 1 + 1)) *
        (Complex.Gammaℝ (s + (k₂ : ℂ) - 2) * Complex.Gammaℝ (s + (k₂ : ℂ) - 2 + 1))) ∧
      Differentiable ℂ (fun s => (spinLFactor k₁ k₂ s)⁻¹) ∧
      Differentiable ℂ (fun s => (stdLFactor k₁ k₂ s)⁻¹) ∧
      (∀ s : ℂ, 0 < s.re → spinLFactor k₁ k₂ s ≠ 0 ∧ stdLFactor k₁ k₂ s ≠ 0) := by
  have hsp : ∀ s : ℂ, spinLFactor k₁ k₂ s =
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2) *
        Complex.Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1) *
        (Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2) *
         Complex.Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1)) := by
    intro s; simp only [spinLFactor, Gammaℝ_mul_Gammaℝ_add_one]
  have hst : ∀ s : ℂ, stdLFactor k₁ k₂ s =
        Complex.Gammaℝ s *
        (Complex.Gammaℝ (s + (k₁ : ℂ) - 1) * Complex.Gammaℝ (s + (k₁ : ℂ) - 1 + 1)) *
        (Complex.Gammaℝ (s + (k₂ : ℂ) - 2) * Complex.Gammaℝ (s + (k₂ : ℂ) - 2 + 1)) := by
    intro s; simp only [stdLFactor, Gammaℝ_mul_Gammaℝ_add_one]
  refine ⟨hsp, hst, ?_, ?_, ?_⟩
  · have e : (fun s => (spinLFactor k₁ k₂ s)⁻¹) = fun s =>
        (Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2))⁻¹ * (Gammaℝ (s + ((k₁ + k₂ : ℂ) - 3) / 2 + 1))⁻¹ *
        ((Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2))⁻¹ *
          (Gammaℝ (s + ((k₁ : ℂ) - (k₂ : ℂ) + 1) / 2 + 1))⁻¹) := by
      funext s; rw [hsp s]; simp only [mul_inv]
    rw [e]
    exact ((hinv _ (by fun_prop)).mul (hinv _ (by fun_prop))).mul
      ((hinv _ (by fun_prop)).mul (hinv _ (by fun_prop)))
  · have e : (fun s => (stdLFactor k₁ k₂ s)⁻¹) = fun s =>
        (Gammaℝ s)⁻¹ *
        ((Gammaℝ (s + (k₁ : ℂ) - 1))⁻¹ * (Gammaℝ (s + (k₁ : ℂ) - 1 + 1))⁻¹) *
        ((Gammaℝ (s + (k₂ : ℂ) - 2))⁻¹ * (Gammaℝ (s + (k₂ : ℂ) - 2 + 1))⁻¹) := by
      funext s; rw [hst s]; simp only [mul_inv]
    rw [e]
    exact (differentiable_Gammaℝ_inv.mul ((hinv _ (by fun_prop)).mul (hinv _ (by fun_prop)))).mul
      ((hinv _ (by fun_prop)).mul (hinv _ (by fun_prop)))
  · intro s hs
    have c1 : (2 : ℝ) ≤ k₂ := by exact_mod_cast h2
    have c2 : (k₂ : ℝ) ≤ k₁ := by exact_mod_cast h12
    refine ⟨?_, ?_⟩
    · rw [hsp s]
      refine mul_ne_zero (mul_ne_zero (gne _ _ hs ?_) ?_) (mul_ne_zero (gne _ _ hs ?_) ?_)
      · simp; linarith
      · rw [add_assoc]; exact gne _ _ hs (by simp; linarith)
      · simp; linarith
      · rw [add_assoc]; exact gne _ _ hs (by simp; linarith)
    · rw [hst s]
      refine mul_ne_zero (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (mul_ne_zero ?_ ?_))
        (mul_ne_zero ?_ ?_)
      · rw [add_sub_assoc]; exact gne _ _ hs (by simp; linarith)
      · rw [add_sub_assoc, add_assoc]; exact gne _ _ hs (by simp)
      · rw [add_sub_assoc]; exact gne _ _ hs (by simp; linarith)
      · rw [add_sub_assoc, add_assoc]; exact gne _ _ hs (by simp; linarith)

theorem diag_eig (t₁ t₂ ν : ℂ) (h1 : t₁ ≠ 0) (h2 : t₂ ≠ 0) (hν : ν ≠ 0) :
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 0) = stdBasisVec 0 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 1) = (ν⁻¹ * t₁ * t₂) • stdBasisVec 1 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 2) = (ν * t₁⁻¹ * t₂⁻¹) • stdBasisVec 2 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 3) = (t₁ * t₂⁻¹) • stdBasisVec 3 ∧
      stdAction (gsp4Diag t₁ t₂ ν) ν (stdBasisVec 4) = (t₁⁻¹ * t₂) • stdBasisVec 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, gsp4Diag, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;>
    field_simp)

set_option maxHeartbeats 1000000 in
theorem j0 : stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 1000000 in
theorem j1 : stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 1000000 in
theorem j2 : stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 1000000 in
theorem j3 : stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

set_option maxHeartbeats 1000000 in
theorem j4 : stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [stdAction, J4, stdBasisVec, Matrix.mul_apply, Fin.sum_univ_four]

theorem j_act :
    (stdAction J4 1 (stdBasisVec 0) = stdBasisVec 0 ∧
      stdAction J4 1 (stdBasisVec 1) = stdBasisVec 2 ∧
      stdAction J4 1 (stdBasisVec 2) = stdBasisVec 1 ∧
      stdAction J4 1 (stdBasisVec 3) = stdBasisVec 4 ∧
      stdAction J4 1 (stdBasisVec 4) = stdBasisVec 3) := ⟨j0, j1, j2, j3, j4⟩

end OMA.P_mo_343798

open OMA.P_mo_343798 in
/-- Explicit 4x4 matrix computations, a linear equiv stdSpace ≃ ℂ^5, and Gammaℂ = Gammaℝ·Gammaℝ(+1) with Mathlib's Gammaℝ nonvanishing/entire-inverse lemmas. -/
theorem OMA.solution : type_of% @OMA.S_mo_343798.main :=
  ⟨J4_t, J4_sq, J4_gsp, diag_gsp, finrank5, preserves, basis_mem, diag_eig, j_act, lpart⟩
