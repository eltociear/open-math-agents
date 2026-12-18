import OMAStatements.S_mo_240194
import Mathlib

namespace OMA.P_mo_240194
open OMA.S_mo_240194 Set
open scoped ContDiff

noncomputable def gg (x : ℝ) : ℂ :=
  Complex.exp (((Real.pi / 2 * Real.smoothTransition (2 * x - 1 / 2) : ℝ) : ℂ) * Complex.I)

theorem gg_zero_of {x : ℝ} (hx : x ≤ 1 / 4) : gg x = 1 := by
  unfold gg
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem gg_one_of {x : ℝ} (hx : 3 / 4 ≤ x) : gg x = Complex.I := by
  unfold gg
  rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem gg_smooth : ContDiff ℝ ∞ gg := by
  unfold gg
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  apply Complex.ofRealCLM.contDiff.comp
  apply contDiff_const.mul
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem cauchy (v : ℂ × ℂ) : v ∈ cauchyData ↔ v.1 = v.2 := by
  constructor
  · rintro ⟨f, hf, hD, rfl⟩
    have hd : Differentiable ℝ f := hf.differentiable (by simp)
    have h0 : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 := by
      apply constant_of_has_deriv_right_zero hd.continuous.continuousOn
      intro x hx
      have := hD x (Ico_subset_Icc_self hx)
      simp only [intervalDirac, mul_eq_zero, Complex.I_ne_zero, false_or] at this
      have h := (hd x).hasDerivAt
      rw [this] at h
      exact h.hasDerivWithinAt
    exact (h0 1 (by simp)).symm
  · intro h
    refine ⟨fun _ => v.1, contDiff_const, fun x _ => by simp [intervalDirac], ?_⟩
    ext <;> simp [h]

end OMA.P_mo_240194

/-- Interval W = [0,1], Calderón graph c = 1, Lagrangian l = -1, gauge g winding from 1 to i with
p = -i: the arguments π/2 + π + π/2 sum to 2π, so the triple index is 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  open OMA.S_mo_240194 OMA.P_mo_240194 in
  refine ⟨gg, -1, 1, -Complex.I, gg_smooth, ?_, ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩,
    by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro x; unfold gg; exact Complex.norm_exp_ofReal_mul_I _
  · intro x hx; rw [gg_zero_of hx.2, gg_zero_of (by norm_num)]
  · intro x hx; rw [gg_one_of (by linarith [hx.1]), gg_one_of (by norm_num)]
  · intro v
    rw [cauchy]
    simp only [graphProjection, star_one, one_mul, Prod.ext_iff]
    constructor
    · rintro ⟨h1, -⟩; linear_combination (-2) * h1
    · intro h; constructor <;> rw [h] <;> ring
  · intro v
    simp only [boundaryAction, graphProjection, gg_zero_of (show (0:ℝ) ≤ 1/4 by norm_num),
      gg_one_of (show (3/4:ℝ) ≤ 1 by norm_num), star_neg, star_one, Complex.star_def,
      Complex.conj_I, Prod.ext_iff]
    constructor <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp only [tripleIndex, star_neg, star_one,
      mul_neg, mul_one, neg_neg, Complex.arg_I, Complex.arg_neg_one, Complex.arg_neg_I]
    have := Real.pi_pos
    apply div_ne_zero <;> linarith
