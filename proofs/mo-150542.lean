import OMAStatements.S_mo_150542
import Mathlib.Tactic

namespace OMA.P_mo_150542
open OMA.S_mo_150542

theorem ico_syz {R : Type*} [CommRing R] (r : R) :
    icoT r ^ 2 - icoH r ^ 3 = 1728 * icoF r ^ 5 := by
  simp only [icoT, icoH, icoF]; ring

theorem oct_syz {R : Type*} [CommRing R] (r : R) :
    octH r ^ 3 - octT r ^ 2 = 108 * octF r ^ 4 := by
  simp only [octT, octH, octF]; ring

theorem lam_syz {R : Type*} [CommRing R] (lam : R) :
    256 * (lam ^ 2 - lam + 1) ^ 3 - 1728 * (lam ^ 2 * (lam - 1) ^ 2) =
        64 * ((lam + 1) * (2 * lam - 1) * (lam - 2)) ^ 2 := by ring

theorem icoF_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    icoF (-r⁻¹) = icoF r / r ^ 12 := by
  simp only [icoF]; field_simp; ring

theorem icoH_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    icoH (-r⁻¹) = icoH r / r ^ 20 := by
  simp only [icoH]; field_simp; ring

theorem octF_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    octF r⁻¹ = -octF r / r ^ 6 := by
  simp only [octF]; field_simp; ring

theorem octH_inv {K : Type*} [Field K] (r : K) (hr : r ≠ 0) :
    octH r⁻¹ = octH r / r ^ 8 := by
  simp only [octH]; field_simp; ring

end OMA.P_mo_150542

/-- All parts are polynomial identities checked by `ring`, plus rescaling the invariants under
`r ↦ -r⁻¹`, `r ↦ r⁻¹` and `λ ↦ 1 - λ, λ⁻¹` with `field_simp`. -/
theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  open OMA.S_mo_150542 OMA.P_mo_150542 in
  refine ⟨fun R _ r => ico_syz r, ?_, ?_, fun R _ r => oct_syz r, ?_, fun R _ lam => lam_syz lam, ?_⟩
  · intro K _ r h
    have h5 : icoF r ^ 5 ≠ 0 := pow_ne_zero 5 h
    rw [eq_div_iff h5, sub_mul, icoJ, div_mul_cancel₀ _ h5]
    linear_combination (-1 : K) * ico_syz r
  · intro K _ r hr
    refine ⟨by rw [inv_neg, inv_inv]; ring, fun h => ?_⟩
    have h12 : r ^ 12 ≠ 0 := pow_ne_zero _ hr
    refine ⟨by rw [icoF_inv r hr]; exact div_ne_zero h h12, ?_⟩
    rw [icoJ, icoJ, icoF_inv r hr, icoH_inv r hr]
    field_simp
  · intro K _ r h
    have h4 : octF r ^ 4 ≠ 0 := pow_ne_zero 4 h
    refine ⟨?_, fun hr => ?_⟩
    · rw [eq_div_iff h4, sub_mul, octJ, div_mul_cancel₀ _ h4]
      linear_combination (16 : K) * oct_syz r
    · have h6 : r ^ 6 ≠ 0 := pow_ne_zero _ hr
      refine ⟨by rw [octF_inv r hr]; exact div_ne_zero (neg_ne_zero.2 h) h6, ?_⟩
      rw [octJ, octJ, octF_inv r hr, octH_inv r hr]
      field_simp
  · intro K _ lam h0 h1
    have h1' : lam - 1 ≠ 0 := sub_ne_zero.2 h1
    have hd : lam ^ 2 * (lam - 1) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h1')
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_div_iff hd, sub_mul, lamJ, div_mul_cancel₀ _ hd]
      linear_combination lam_syz lam
    · unfold lamJ
      congr 1 <;> ring
    · unfold lamJ
      have h1'' : lam⁻¹ - 1 ≠ 0 := by
        rw [sub_ne_zero]; intro h; apply h1; rw [← inv_inv lam, h, inv_one]
      field_simp
      ring
