import OMAStatements.S_mo_413170
import Mathlib

namespace OMA.P_mo_413170

open OMA.S_mo_413170

lemma hq (A B C : ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => A + B * x + C * x ^ 2) (B + 2 * C * x) x := by
  have h1 : HasDerivAt (fun x : ℝ => B * x) B x := by
    simpa using (hasDerivAt_id' x).const_mul B
  have h2 : HasDerivAt (fun x : ℝ => C * x ^ 2) (C * (2 * x)) x := by
    have := (hasDerivAt_pow 2 x).const_mul C
    simpa using this
  have h3 : HasDerivAt (fun x : ℝ => A + B * x + C * x ^ 2) (0 + B + C * (2 * x)) x :=
    ((hasDerivAt_const x A).add h1).add h2
  have e : (0 + B + C * (2 * x)) = B + 2 * C * x := by ring
  rw [e] at h3
  exact h3

lemma logq (A B C : ℝ) (hA : 0 < A) :
    deriv (deriv (fun x : ℝ => Real.log (A + B * x + C * x ^ 2))) 0 =
      2 * C / A - B ^ 2 / A ^ 2 := by
  have hc : Continuous (fun x : ℝ => A + B * x + C * x ^ 2) := by fun_prop
  have ev : ∀ᶠ x in nhds (0:ℝ), 0 < A + B * x + C * x ^ 2 :=
    (isOpen_lt continuous_const hc).mem_nhds (by simpa using hA)
  have e1 : deriv (fun x : ℝ => Real.log (A + B * x + C * x ^ 2)) =ᶠ[nhds 0]
      fun x => (B + 2 * C * x) / (A + B * x + C * x ^ 2) := by
    filter_upwards [ev] with x hx
    exact ((hq A B C x).log hx.ne').deriv
  rw [e1.deriv_eq]
  have h3 : HasDerivAt (fun x : ℝ => B + 2 * C * x) (2 * C) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul (2 * C)).const_add B
    simpa using this
  have h4 := h3.div (hq A B C 0) (by simpa using hA.ne')
  have hA' : A ≠ 0 := hA.ne'
  refine h4.deriv.trans ?_
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  field_simp

lemma mixed (A B C ρ : ℝ) (hA : 0 < A) :
    deriv (fun u : ℝ => deriv (fun x : ℝ =>
      Real.log (A + B * x + C * x ^ 2 + u ^ 2 * ρ)) 0) 0 = 0 := by
  have hc : Continuous (fun u : ℝ => A + u ^ 2 * ρ) := by fun_prop
  have ev : ∀ᶠ u in nhds (0:ℝ), 0 < A + u ^ 2 * ρ :=
    (isOpen_lt continuous_const hc).mem_nhds (by simpa using hA)
  have e1 : (fun u : ℝ => deriv (fun x : ℝ =>
      Real.log (A + B * x + C * x ^ 2 + u ^ 2 * ρ)) 0) =ᶠ[nhds 0]
      fun u => B / (A + u ^ 2 * ρ) := by
    filter_upwards [ev] with u hu
    have h1 := ((hq A B C 0).add_const (u ^ 2 * ρ)).log (by simpa using hu.ne')
    refine h1.deriv.trans ?_
    simp
  rw [e1.deriv_eq]
  have hd : HasDerivAt (fun u : ℝ => A + u ^ 2 * ρ) 0 0 := by
    have := ((hasDerivAt_pow 2 (0:ℝ)).mul_const ρ).const_add A
    simpa using this
  have h4 := (hasDerivAt_const (0:ℝ) B).div hd (by simpa using hA.ne')
  refine h4.deriv.trans ?_
  simp

lemma nsq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a ξ : V) (z : ℂ) :
    ‖a + z • ξ‖ ^ 2 = ‖a‖ ^ 2 + 2 * (z * inner ℂ a ξ).re + ‖z‖ ^ 2 * ‖ξ‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, norm_smul, mul_pow]
  rfl

lemma nsq_x {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a ξ : V) (x : ℝ) :
    ‖a + (x : ℂ) • ξ‖ ^ 2 =
      ‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2 := by
  rw [nsq]
  simp only [Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

lemma nsq_y {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a ξ : V) (y : ℝ) :
    ‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2 =
      ‖a‖ ^ 2 + (-(2 * (inner ℂ a ξ).im)) * y + ‖ξ‖ ^ 2 * y ^ 2 := by
  rw [nsq]
  have h1 : ((y : ℂ) * Complex.I * inner ℂ a ξ).re = -(y * (inner ℂ a ξ).im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have h2 : ‖(y : ℂ) * Complex.I‖ ^ 2 = y ^ 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]
  ring

lemma fs_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a ξ : V) :
    fubiniStudyForm a ξ ξ =
      (((‖ξ‖ ^ 2 * ‖a‖ ^ 2 - ‖inner ℂ ξ a‖ ^ 2) / ‖a‖ ^ 4 : ℝ) : ℂ) := by
  unfold fubiniStudyForm
  have h1 : inner ℂ ξ ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : inner ℂ ξ a * inner ℂ a ξ = ((‖inner ℂ ξ a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm a ξ, Complex.mul_conj']
    norm_cast
  rw [h1, h2]
  push_cast
  ring

end OMA.P_mo_413170

open OMA.S_mo_413170 OMA.P_mo_413170 in
/-- Algebraic identities by sesquilinearity and Cauchy–Schwarz; the Laplacians come from differentiating log of an explicit quadratic twice at 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_413170.main := by
  intro V _ _ a ha
  have hA : 0 < ‖a‖ ^ 2 := by positivity
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have haa : inner ℂ a a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η
    unfold fubiniStudyForm
    rw [map_div₀, map_sub, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_conj_symm, inner_conj_symm, inner_conj_symm]
    ring
  · intro c hc ξ η
    unfold fubiniStudyForm
    have hcc : (starRingEnd ℂ) c * c = ((‖c‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' c
    have hc' : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 hc
    have hna' : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hna
    have hcc' : c * (starRingEnd ℂ) c = ((‖c‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_comm]; exact hcc
    simp only [inner_smul_left, inner_smul_right, norm_smul]
    push_cast
    field_simp
    rw [hcc']
    ring
  · intro c ξ
    unfold fubiniStudyForm
    constructor
    · rw [inner_smul_left, inner_smul_left, haa]
      ring_nf
    · rw [inner_smul_right, inner_smul_right, haa]
      ring_nf
  · intro ξ
    rw [fs_self]
    have hcs : ‖inner ℂ ξ a‖ ^ 2 ≤ ‖ξ‖ ^ 2 * ‖a‖ ^ 2 := by
      have := norm_inner_le_norm (𝕜 := ℂ) ξ a
      nlinarith [norm_nonneg (inner ℂ ξ a), norm_nonneg ξ, norm_nonneg a]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      apply div_nonneg _ (by positivity)
      linarith
    · intro h0 hξ
      rw [Complex.ofReal_re]
      have h0' : inner ℂ ξ a = 0 := inner_eq_zero_symm.1 h0
      rw [h0', norm_zero]
      have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hap : 0 < ‖a‖ := norm_pos_iff.2 ha
      have e : (‖ξ‖ ^ 2 * ‖a‖ ^ 2 - 0 ^ 2) / ‖a‖ ^ 4 = ‖ξ‖ ^ 2 * ‖a‖ ^ 2 / ‖a‖ ^ 4 := by ring
      rw [e]
      positivity
  · intro ξ ρ
    refine ⟨?_, ?_, ?_⟩
    · have e1 : (fun x : ℝ => Real.log (‖a + (x : ℂ) • ξ‖ ^ 2)) =
          fun x : ℝ => Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x + ‖ξ‖ ^ 2 * x ^ 2) := by
        funext x; rw [nsq_x]
      have e2 : (fun y : ℝ => Real.log (‖a + ((y : ℂ) * Complex.I) • ξ‖ ^ 2)) =
          fun y : ℝ => Real.log (‖a‖ ^ 2 + (-(2 * (inner ℂ a ξ).im)) * y + ‖ξ‖ ^ 2 * y ^ 2) := by
        funext y; rw [nsq_y]
      rw [e1, e2, logq _ _ _ hA, logq _ _ _ hA, fs_self, Complex.ofReal_re]
      have hn : ‖inner ℂ ξ a‖ ^ 2 = (inner ℂ a ξ).re ^ 2 + (inner ℂ a ξ).im ^ 2 := by
        rw [← inner_conj_symm ξ a, Complex.norm_conj, Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [hn]
      field_simp
      ring
    · have e1 : (fun u : ℝ => Real.log (‖a‖ ^ 2 + u ^ 2 * ρ)) =
          fun u : ℝ => Real.log (‖a‖ ^ 2 + 0 * u + ρ * u ^ 2) := by
        funext u; ring_nf
      rw [e1, logq _ _ _ hA]
      field_simp
      ring
    · have e1 : (fun u : ℝ => deriv (fun x : ℝ =>
          Real.log (‖a + (x : ℂ) • ξ‖ ^ 2 + u ^ 2 * ρ)) 0) =
          fun u : ℝ => deriv (fun x : ℝ => Real.log (‖a‖ ^ 2 + (2 * (inner ℂ a ξ).re) * x +
            ‖ξ‖ ^ 2 * x ^ 2 + u ^ 2 * ρ)) 0 := by
        funext u
        congr 1
        funext x
        rw [nsq_x]
      rw [e1]
      exact mixed _ _ _ _ hA
