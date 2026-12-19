import OMAStatements.S_mo_82303
namespace OMA.P_mo_82303
open OMA.S_mo_82303 Matrix

lemma colsum_nonneg (T : Mat) (j : Fin 4) : 0 ≤ columnSum T j :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma le_normOne (T : Mat) (j : Fin 4) : columnSum T j ≤ normOne T :=
  Finset.le_sup' (columnSum T) (Finset.mem_univ j)

lemma normOne_le (T : Mat) (x : ℝ) (h : ∀ j, columnSum T j ≤ x) : normOne T ≤ x :=
  Finset.sup'_le _ _ (fun j _ => h j)

lemma normOne_nonneg (T : Mat) : 0 ≤ normOne T :=
  (colsum_nonneg T 0).trans (le_normOne T 0)

lemma colsum_ne (T : Mat) (h : T.det ≠ 0) (j : Fin 4) : columnSum T j ≠ 0 := by
  intro h0
  apply h
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg (T i j))).mp h0 i
    (Finset.mem_univ _)
  exact norm_eq_zero.mp this

lemma colsum_mul_diag (M : Mat) (e : Vec) (j : Fin 4) :
    columnSum (M * diagonal e) j = ‖e j‖ * columnSum M j := by
  unfold columnSum
  simp only [mul_diagonal, norm_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

lemma key (B : Mat) (hB : B.det ≠ 0) (h1 : ∀ j, columnSum B j = 1) (e : Vec)
    (he : ∀ j, e j ≠ 0) : condition B ≤ condition (B * diagonal e) := by
  have hn1 : normOne B = 1 :=
    le_antisymm (normOne_le B 1 (fun j => (h1 j).le)) ((h1 0).symm.le.trans (le_normOne B 0))
  set N := B * diagonal e with hN
  set K := diagonal (fun i => (e i)⁻¹) * B⁻¹ with hK
  have hKN : K * N = 1 := by
    have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
    rw [hK, hN, Matrix.mul_assoc, ← Matrix.mul_assoc B⁻¹, Matrix.nonsing_inv_mul B hu,
      Matrix.one_mul, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (he i)
  have hNinv : N⁻¹ = K := Matrix.inv_eq_left_inv hKN
  have hei : ∀ i, ‖e i‖ ≤ normOne N := fun i => by
    have := le_normOne N i
    rw [hN, colsum_mul_diag, h1, mul_one] at this
    exact this
  unfold condition
  rw [hn1, one_mul, hNinv]
  apply normOne_le
  intro j
  have hNn := normOne_nonneg N
  calc columnSum B⁻¹ j = ∑ i, ‖e i‖ * (‖(e i)⁻¹‖ * ‖B⁻¹ i j‖) := by
        unfold columnSum
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (he i)), one_mul]
    _ ≤ ∑ i, normOne N * (‖(e i)⁻¹‖ * ‖B⁻¹ i j‖) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hei i) (by positivity))
    _ = normOne N * columnSum K j := by
        rw [← Finset.mul_sum]
        congr 1
        unfold columnSum
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hK, diagonal_mul, norm_mul]
    _ ≤ normOne N * normOne K := mul_le_mul_of_nonneg_left (le_normOne K j) hNn

end OMA.P_mo_82303

/-- Expand determinants of diagonal scalings; `B * diag d = A`; and for the 1-norm,
`‖B⁻¹‖ ≤ ‖B D‖ ‖(B D)⁻¹‖` when B has unit column sums (van der Sluis). -/
theorem OMA.solution : type_of% @OMA.S_mo_82303.main := by
  intro T Jx Jy Hx Hy v A B d
  have hdetA : A.det = T.det * ∏ j, v j := by
    simp only [A, Matrix.det_mul, Matrix.det_diagonal]
  refine ⟨?_, ?_, ?_⟩
  · rw [hdetA, mul_eq_zero, Finset.prod_eq_zero_iff]
    simp
  · intro h u
    rw [Matrix.det_mul, h, zero_mul]
  · intro hA
    rw [hdetA] at hA
    have hT : T.det ≠ 0 := left_ne_zero_of_mul hA
    have hv : ∀ j, v j ≠ 0 := fun j hj =>
      right_ne_zero_of_mul hA (Finset.prod_eq_zero (Finset.mem_univ j) hj)
    have hc : ∀ j, (OMA.S_mo_82303.columnSum T j : ℂ) ≠ 0 := fun j =>
      Complex.ofReal_ne_zero.mpr (OMA.P_mo_82303.colsum_ne T hT j)
    have hd : ∀ j, d j ≠ 0 := fun j => mul_ne_zero (hc j) (hv j)
    have hB1 : ∀ j, OMA.S_mo_82303.columnSum B j = 1 := fun j => by
      show OMA.S_mo_82303.columnSum (T * Matrix.diagonal _) j = 1
      rw [OMA.P_mo_82303.colsum_mul_diag, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (OMA.P_mo_82303.colsum_nonneg T j)]
      exact inv_mul_cancel₀ (OMA.P_mo_82303.colsum_ne T hT j)
    have hBdet : B.det ≠ 0 := by
      show (T * Matrix.diagonal _).det ≠ 0
      rw [Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero hT (Finset.prod_ne_zero_iff.mpr (fun j _ => inv_ne_zero (hc j)))
    have hBd : B * Matrix.diagonal d = A := by
      show T * Matrix.diagonal _ * Matrix.diagonal _ = T * Matrix.diagonal v
      rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 2
      funext j
      show (OMA.S_mo_82303.columnSum T j : ℂ)⁻¹ * ((OMA.S_mo_82303.columnSum T j : ℂ) * v j) = v j
      rw [← mul_assoc, inv_mul_cancel₀ (hc j), one_mul]
    have hAd : A * Matrix.diagonal (fun j => (d j)⁻¹) = B := by
      rw [← hBd, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      conv_rhs => rw [← Matrix.mul_one B]
      rw [← Matrix.diagonal_one]
      congr 2
      funext j
      exact mul_inv_cancel₀ (hd j)
    refine ⟨hd, hB1, hBdet, ?_, ?_, ?_⟩
    · intro a b
      rw [Matrix.mulVec_mulVec, hBd]
    · intro z b
      rw [Matrix.mulVec_mulVec, hAd]
    · intro u hu
      have : A * Matrix.diagonal u = B * Matrix.diagonal (fun j => d j * u j) := by
        rw [← hBd, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      rw [this]
      exact OMA.P_mo_82303.key B hBdet hB1 _ (fun j => mul_ne_zero (hd j) (hu j))
