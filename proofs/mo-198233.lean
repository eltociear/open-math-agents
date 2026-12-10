import OMAStatements.S_mo_198233
import Mathlib

open Polynomial

namespace OMA.S_mo_198233.Aux

theorem eval_root_of_factor {A : Type} [CommRing A] (m : Ideal A)
    (hsep : ∀ x : A, (∀ n : ℕ, x ∈ m ^ n) → x = 0) (g : A[X]) (r : A) (hr : r ∈ m)
    (u : PowerSeries A)
    (h : (g : PowerSeries A) = (PowerSeries.X - PowerSeries.C r) * u) : g.eval r = 0 := by
  have hc0 : g.coeff 0 = -(r * PowerSeries.coeff 0 u) := by
    have := congrArg (PowerSeries.coeff 0) h
    rw [Polynomial.coeff_coe] at this
    rw [this, sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_C_mul]
    ring
  have hcs : ∀ k : ℕ, g.coeff (k + 1) =
      PowerSeries.coeff k u - r * PowerSeries.coeff (k + 1) u := by
    intro k
    have := congrArg (PowerSeries.coeff (k + 1)) h
    rw [Polynomial.coeff_coe] at this
    rw [this, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), g.coeff i * r ^ i =
      -(PowerSeries.coeff n u * r ^ (n + 1)) := by
    intro n
    induction n with
    | zero => simp [hc0]; ring
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hcs]
      ring
  set N := g.natDegree
  have hpow : ∀ j : ℕ, PowerSeries.coeff N u = r ^ j * PowerSeries.coeff (N + j) u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 : g.coeff (N + j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcs] at h0
      rw [ih, sub_eq_zero.mp h0, ← add_assoc]
      ring
  have hN : PowerSeries.coeff N u = 0 := by
    apply hsep
    intro n
    rw [hpow n]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hr n)
  rw [Polynomial.eval_eq_sum_range, hsum, hN]
  simp

end OMA.S_mo_198233.Aux

open OMA.S_mo_198233 OMA.S_mo_198233.Aux in
/-- Part 1 is Mathlib's Weierstrass division/preparation; for parts 2 and 3, a factorization
g = (X - r) u with r ∈ 𝔪 forces u to be a polynomial (by separatedness), so g(r) = 0;
for ℤ_(5) this gives a root of X^2+4X+5, impossible after mapping to ℝ. -/
theorem OMA.solution : type_of% @OMA.S_mo_198233.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ f g hg
    exact ⟨PowerSeries.exists_isWeierstrassDivision f hg,
      PowerSeries.exists_isWeierstrassFactorization hg⟩
  · intro A _ _ hsep H
    refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
    intro f hf a₀ h1 h2
    set g := f.comp (X + C a₀) with hgdef
    have hg0 : g.coeff 0 = f.eval a₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hgdef, Polynomial.eval_comp]; simp
    have hg1 : g.coeff 1 = f.derivative.eval a₀ := by
      have : g.coeff 1 = (Polynomial.derivative g).eval 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
      rw [this, hgdef, Polynomial.derivative_comp]; simp
    obtain ⟨r, u, hr, hfac⟩ := H g (hg0 ▸ h1) (hg1 ▸ h2)
    refine ⟨r + a₀, ?_, by simpa using hr⟩
    have hfac' : (g : PowerSeries A) = (PowerSeries.X - PowerSeries.C r) * u := by
      simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        Polynomial.coe_C] using hfac
    have := eval_root_of_factor _ hsep g r hr u hfac'
    rw [hgdef, Polynomial.eval_comp] at this
    simpa [Polynomial.IsRoot, add_comm] using this
  · have hP : (Ideal.span ({(5 : ℤ)} : Set ℤ)).IsPrime :=
      (Ideal.span_singleton_prime (by norm_num)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by norm_num))
    refine ⟨hP, ?_⟩
    intro A g
    have h5 : (5 : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      have : (5 : A) = algebraMap ℤ A 5 := by simp
      rw [this]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self 5)
    refine ⟨?_, ?_, ?_⟩
    · simpa [g] using h5
    · have hmem : (4 : ℤ) ∈ (Ideal.span ({(5 : ℤ)} : Set ℤ)).primeCompl := by
        show (4 : ℤ) ∉ Ideal.span ({(5 : ℤ)} : Set ℤ)
        rw [Ideal.mem_span_singleton]; norm_num
      have := IsLocalization.map_units A (⟨4, hmem⟩ : (Ideal.span ({(5 : ℤ)} : Set ℤ)).primeCompl)
      simpa [g] using this
    · rintro ⟨r, u, hr, hfac⟩
      have hne : IsLocalRing.maximalIdeal A ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
      have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal A) hne
      have hsep : ∀ x : A, (∀ n : ℕ, x ∈ IsLocalRing.maximalIdeal A ^ n) → x = 0 := by
        intro x hx
        have : x ∈ ⨅ i : ℕ, IsLocalRing.maximalIdeal A ^ i := Ideal.mem_iInf.mpr hx
        rw [hinf] at this
        exact (Ideal.mem_bot).mp this
      have hfac' : (g : PowerSeries A) = (PowerSeries.X - PowerSeries.C r) * u := by
        simpa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
          Polynomial.coe_C] using hfac
      have hroot := eval_root_of_factor _ hsep g r hr u hfac'
      have hunits : ∀ y : (Ideal.span ({(5 : ℤ)} : Set ℤ)).primeCompl,
          IsUnit ((Int.castRingHom ℝ) (y : ℤ)) := by
        rintro ⟨y, hy⟩
        apply isUnit_iff_ne_zero.mpr
        intro h0
        apply hy
        have : y = 0 := by simpa using h0
        rw [this]; exact Ideal.zero_mem _
      let φ : A →+* ℝ := IsLocalization.lift hunits
      have hr2 : r ^ 2 + 4 * r + 5 = 0 := by simpa [g] using hroot
      have := congrArg φ hr2
      simp only [map_add, map_pow, map_mul, map_ofNat, map_zero] at this
      nlinarith [sq_nonneg (φ r + 2)]
