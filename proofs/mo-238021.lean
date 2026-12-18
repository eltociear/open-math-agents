import OMAStatements.S_mo_238021

namespace OMA.P_mo_238021
open Matrix OMA.S_mo_238021
open scoped ComplexConjugate

theorem det_conj_self {n : ℕ} {A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ}
    (h : IsDiagonalFrame A) : conj A.det * A.det = 1 := by
  rw [← Complex.star_def, ← det_conjTranspose, ← det_mul, h.1, det_one]

theorem norm_det {n : ℕ} {A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ}
    (h : IsDiagonalFrame A) : ‖A.det‖ = 1 := by
  have h1 := det_conj_self h
  rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm] at h1
  have h2 : ‖A.det‖ ^ 2 = 1 := by exact_mod_cast h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem map_eq {n : ℕ} {A A' : Matrix (DoubleIndex n) (DoubleIndex n) ℂ}
    (h : IsDiagonalFrame A) (h' : IsDiagonalFrame A') :
    (Aᴴ * A').map (starRingEnd ℂ) = Aᴴ * A' := by
  ext j k
  simp only [map_apply, mul_apply, conjTranspose_apply, Fintype.sum_sum_type, h.2, h'.2,
    map_add, map_sum, map_mul, Complex.star_def, Complex.conj_conj]
  rw [add_comm]

theorem det_sq_eq {n : ℕ} {A A' : Matrix (DoubleIndex n) (DoubleIndex n) ℂ}
    (h : IsDiagonalFrame A) (h' : IsDiagonalFrame A') : A'.det ^ 2 = A.det ^ 2 := by
  have hd : conj (star A.det * A'.det) = star A.det * A'.det := by
    rw [← det_conjTranspose, ← det_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_eq h h']
  have hu := det_conj_self h
  have hu' := det_conj_self h'
  simp only [map_mul, Complex.star_def, Complex.conj_conj] at hd
  calc A'.det ^ 2 = (conj A.det * A.det) * A'.det ^ 2 := by rw [hu, one_mul]
    _ = A.det * A'.det * (conj A.det * A'.det) := by ring
    _ = A.det * A'.det * (A.det * conj A'.det) := by rw [hd]
    _ = A.det ^ 2 * (conj A'.det * A'.det) := by ring
    _ = A.det ^ 2 := by rw [hu', mul_one]

noncomputable def a : ℂ := ⟨1 / 2, 1 / 2⟩
noncomputable def b : ℂ := ⟨1 / 2, -1 / 2⟩

theorem star_a : star a = b := Complex.ext (by norm_num [a, b]) (by norm_num [a, b])
theorem star_b : star b = a := Complex.ext (by norm_num [a, b]) (by norm_num [a, b])
theorem conj_a : conj a = b := star_a
theorem conj_b : conj b = a := star_b
theorem h1 : b * a + a * b = 1 :=
  Complex.ext (by norm_num [a, b]) (by norm_num [a, b])
theorem h1' : a * b + b * a = 1 := by rw [add_comm]; exact h1
theorem h0 : b * b + a * a = 0 :=
  Complex.ext (by norm_num [a, b]) (by norm_num [a, b])
theorem h0' : a * a + b * b = 0 := by rw [add_comm]; exact h0

noncomputable def A0 (n : ℕ) : Matrix (DoubleIndex n) (DoubleIndex n) ℂ :=
  fromBlocks (a • 1) (b • 1) (b • 1) (a • 1)

theorem frame0 (n : ℕ) : IsDiagonalFrame (A0 n) := by
  constructor
  · rw [A0, fromBlocks_conjTranspose, fromBlocks_multiply]
    simp only [conjTranspose_smul, conjTranspose_one, star_a, star_b, smul_mul_smul_comm, mul_one,
      ← add_smul, h1, h1', h0, h0', one_smul, zero_smul, fromBlocks_one]
  · intro i j
    rcases j with j | j <;>
      simp [A0, fromBlocks, one_apply, conj_a, conj_b, apply_ite (starRingEnd ℂ)]

theorem doubled_det {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ * G = 1) :
    (doubledTransition G).det = 1 := by
  rw [doubledTransition, det_fromBlocks_zero₂₁, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    mul_comm, ← Complex.star_def, ← det_conjTranspose, ← det_mul, hG, det_one]

end OMA.P_mo_238021

open OMA.S_mo_238021 OMA.P_mo_238021 in
/-- Any two diagonal frames differ by a real orthogonal matrix, so `det² ` is a constant unit;
the doubled transitions have determinant `|det G|² = 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n M _ E
  refine ⟨⟨_, frame0 n⟩, fun i j x hx => doubled_det _ (E.unitary_transition i j x hx), ?_⟩
  refine ⟨ContinuousMap.const M (Complex.arg ((A0 n).det ^ 2)), ?_⟩
  intro i x hx A hA
  rw [det_sq_eq (frame0 n) hA]
  have hn : ‖(A0 n).det ^ 2‖ = 1 := by rw [norm_pow, norm_det (frame0 n), one_pow]
  simp only [ContinuousMap.const_apply, Circle.coe_exp]
  calc Complex.exp (↑(Complex.arg ((A0 n).det ^ 2)) * Complex.I)
      = (‖(A0 n).det ^ 2‖ : ℂ) * Complex.exp (↑(Complex.arg ((A0 n).det ^ 2)) * Complex.I) := by
        rw [hn]; simp
    _ = (A0 n).det ^ 2 := Complex.norm_mul_exp_arg_mul_I _
