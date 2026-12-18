import OMAStatements.S_mo_384481
open Polynomial LaurentPolynomial

namespace OMA.P_mo_384481

theorem trunc_invert_X_mul {k : Type} [Field k] (g : Polynomial k) :
    trunc (invert (toLaurent (X * g))) = 0 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, map_add, hp, hq, add_zero]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ',
      Polynomial.toLaurent_C_mul_X_pow, map_mul, invert_C, invert_T, trunc_C_mul_T]
    rw [if_neg (by omega)]

end OMA.P_mo_384481

open OMA.P_mo_384481 in
/-- Taking determinants: det(1 - X·P(T)) = det(T⁻¹·Q(T⁻¹)) after conjugating by U; the left side is a
polynomial with constant term 1, the right side has only negative-degree terms, contradiction. -/
theorem OMA.solution : type_of% @OMA.S_mo_384481.main := by
  intro k _ n _ A B R _ _ _ C
  rintro ⟨a, b, h⟩
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr inferInstance
  have h1 := congrArg C.mR h
  rw [map_add, map_one] at h1
  have hL : C.mR (C.left (C.t * a)) = Polynomial.toLaurent.mapMatrix ((X : Polynomial k) • C.mA a) := by
    rw [C.glueLeft, map_mul, C.coordA, Matrix.smul_mul, one_mul]
  have hY : C.mR (C.right (C.u * b)) * C.U =
      C.U * (OMA.S_mo_384481.atInfinity k).mapMatrix ((X : Polynomial k) • C.mB b) := by
    rw [C.glueRight, map_mul, C.coordB, Matrix.smul_mul, one_mul]
  have hYeq : C.mR (C.right (C.u * b)) =
      Polynomial.toLaurent.mapMatrix (1 - (X : Polynomial k) • C.mA a) := by
    rw [map_sub, map_one, ← h1, hL, add_sub_cancel_left]
  have hdetU : IsUnit C.U.det := by
    have := congrArg Matrix.det C.inv
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact ⟨⟨_, _, this, by rw [mul_comm]; exact this⟩, rfl⟩
  have hdet := congrArg Matrix.det hY
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det _)] at hdet
  have hdet2 := hdetU.mul_left_cancel hdet
  rw [hYeq, ← RingHom.map_det, ← RingHom.map_det, Matrix.det_smul, Fintype.card_fin] at hdet2
  have h3 := congrArg trunc hdet2
  rw [Polynomial.trunc_toLaurent] at h3
  have h4 : trunc ((OMA.S_mo_384481.atInfinity k) (X ^ n * (C.mB b).det)) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', mul_assoc]
    exact trunc_invert_X_mul _
  rw [h4] at h3
  have h5 := congrArg (Polynomial.evalRingHom (0 : k)) h3
  rw [RingHom.map_det, map_zero] at h5
  have h6 : (Polynomial.evalRingHom (0 : k)).mapMatrix (1 - (X : Polynomial k) • C.mA a) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h6, Matrix.det_one] at h5
  exact one_ne_zero h5
