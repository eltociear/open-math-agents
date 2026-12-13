import OMAStatements.S_mo_159412
import Mathlib

namespace OMA.P_mo_159412

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- A square root of `-1` in `ℤ_[5]`, by Hensel's lemma applied to `X ^ 2 + 1` at `2`. -/
theorem exists_i : ∃ z : ℤ_[5], z ^ 2 = -1 := by
  have h1 : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5]) =
      ((5 : ℕ) : ℤ_[5]) := by
    simp <;> norm_num
  have h2 : Polynomial.aeval (2 : ℤ_[5])
      (Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5])) = ((4 : ℤ) : ℤ_[5]) := by
    simp <;> norm_num
  have h4 : ‖((4 : ℤ) : ℤ_[5])‖ = 1 := by
    have hiff := PadicInt.norm_int_lt_one_iff_dvd (p := 5) 4
    have hle := PadicInt.norm_le_one ((4 : ℤ) : ℤ_[5])
    by_contra hne
    have hlt : ‖((4 : ℤ) : ℤ_[5])‖ < 1 := lt_of_le_of_ne hle hne
    have hdvd := hiff.mp hlt
    norm_num at hdvd
  have hnorm : ‖Polynomial.aeval (2 : ℤ_[5]) (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5])‖ <
      ‖Polynomial.aeval (2 : ℤ_[5])
        (Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℤ_[5]))‖ ^ 2 := by
    rw [h1, h2, PadicInt.norm_p, h4]
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  have hz' : z ^ 2 + 1 = 0 := by simpa using hz
  linear_combination hz'

/-- A domain mapping to `ℚ` has no unit of order four, but `ℤ_[5]` does. -/
theorem no_iso (L : Type) [CommRing L] [IsDomain L] (f : L →+* ℚ) (e : Lˣ ≃* ℤ_[5]ˣ) : False := by
  obtain ⟨z, hz⟩ := exists_i
  have hz4 : z ^ 4 = 1 := by
    have h : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [h, hz]
    norm_num
  let u : ℤ_[5]ˣ := Units.ofPowEqOne z 4 hz4 (by norm_num)
  have hu : (u : ℤ_[5]) = z := rfl
  have hu4 : u ^ 4 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hz4]; rfl)
  have hu2 : u ^ 2 ≠ 1 := by
    intro h
    have h' := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, hu, Units.val_one, hz] at h'
    have h2 : (2 : ℤ_[5]) = 0 := by linear_combination (-1 : ℤ_[5]) * h'
    exact two_ne_zero h2
  have hy4 : (e.symm u) ^ 4 = 1 := by rw [← map_pow, hu4, map_one]
  have hy2 : (e.symm u) ^ 2 ≠ 1 := by
    intro h
    apply hu2
    have h' := congrArg e h
    rwa [map_pow, map_one, MulEquiv.apply_symm_apply] at h'
  have h4 : (((e.symm u : Lˣ) : L) ^ 2 - 1) * (((e.symm u : Lˣ) : L) ^ 2 + 1) = 0 := by
    have h' := congrArg Units.val hy4
    rw [Units.val_pow_eq_pow_val, Units.val_one] at h'
    linear_combination h'
  rcases mul_eq_zero.mp h4 with h | h
  · apply hy2
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination h
  · have hf := congrArg f h
    rw [map_add, map_pow, map_one, map_zero] at hf
    nlinarith [sq_nonneg (f ((e.symm u : Lˣ) : L))]

end OMA.P_mo_159412

/-- For `p = 5` the unit group of `ℤ_[5]` contains an element of order four (a square root of `-1`, by Hensel), while the localization is a domain mapping to `ℚ`, where no such unit exists. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159412.main) := by
  intro h
  obtain ⟨e⟩ := h 5
  have h0 : (0 : ℤ) ∈ Ideal.span {((5 : ℕ) : ℤ)} := Ideal.zero_mem _
  haveI hp : (Ideal.span {((5 : ℕ) : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Nat.prime_iff_prime_int.mp (by norm_num))
  haveI : IsDomain (Localization.AtPrime (Ideal.span {((5 : ℕ) : ℤ)})) :=
    IsLocalization.isDomain_localization
      (fun x hx => mem_nonZeroDivisors_of_ne_zero (fun hx0 => hx (hx0 ▸ h0)))
  have hg : ∀ y : (Ideal.span {((5 : ℕ) : ℤ)}).primeCompl, IsUnit (Int.castRingHom ℚ y) := by
    intro y
    have hy : (y : ℤ) ≠ 0 := fun hy0 => y.2 (hy0 ▸ h0)
    simpa [isUnit_iff_ne_zero] using hy
  exact OMA.P_mo_159412.no_iso _ (IsLocalization.lift hg) e
