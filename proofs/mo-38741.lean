import OMAStatements.S_mo_38741
import Mathlib

open Polynomial OMA.S_mo_38741 in
/-- Quotient-group equality is membership of the ratio; det(PMQ) = det P det M det Q with det P, det Q units; X is not a unit of ℚ[X]. -/
theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    simp only [cartierEquation, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq, ← inv_mem_iff]
    have e : ((b / a)⁻¹ * jacobian M hM)⁻¹ = b / (a * jacobian M hM) := by
      simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
      ac_rfl
    rw [e]
  · intro R _ _ n M hM P Q
    have hP : IsUnit P.val.det := P.isUnit.map (Matrix.detMonoidHom)
    have hQ : IsUnit Q.val.det := Q.isUnit.map (Matrix.detMonoidHom)
    have h' : (P.val * M * Q.val).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
    refine ⟨h', ?_⟩
    let w : Rˣ := hP.unit * hQ.unit
    have hj : jacobian (P.val * M * Q.val) h' =
        jacobian M hM * Units.map (algebraMap R (FractionRing R)).toMonoidHom w := by
      apply Units.ext
      simp only [jacobian, Units.val_mul, Units.val_mk0, Units.coe_map, w,
        IsUnit.unit_spec, Matrix.det_mul, map_mul, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_coe]
      ring
    simp only [cartierEquation]
    rw [hj, map_mul]
    have h1 : (QuotientGroup.mk' (regularUnits R))
        (Units.map (algebraMap R (FractionRing R)).toMonoidHom w) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨w, rfl⟩
    rw [h1]
    exact mul_one ((QuotientGroup.mk' (regularUnits R)) (jacobian M hM))
  · have hj : jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp) = 1 := by
      apply Units.ext; simp [jacobian]
    rw [hj, map_one, div_one]
    simp only [cartierEquation, QuotientGroup.mk'_apply]
    rw [Ne, QuotientGroup.eq_one_iff]
    rintro ⟨u, hu⟩
    have hv := congrArg Units.val hu
    simp only [Units.coe_map, affineLineCoordinate, Units.val_mk0, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_coe] at hv
    have := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) hv
    exact Polynomial.not_isUnit_X (this ▸ u.isUnit)
