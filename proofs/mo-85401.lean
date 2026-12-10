import OMAStatements.S_mo_85401
import Mathlib

namespace Pre0Mo85401
open MeasureTheory

variable {d : ℕ}

theorem fderiv_scale (φ : EuclideanSpace ℝ (Fin d) → ℝ) (hφ : Differentiable ℝ φ) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y => φ (r • y)) x‖ ^ 2 = r ^ 2 * ‖fderiv ℝ φ (r • x)‖ ^ 2 := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => r • y)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).const_smul r
  have h2 := ((hφ (r • x)).hasFDerivAt).comp x h1
  have h3 : fderiv ℝ (fun y => φ (r • y)) x =
      (fderiv ℝ φ (r • x)).comp (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
    h2.fderiv
  rw [h3, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]

end Pre0Mo85401

theorem OMA.solution : type_of% @OMA.S_mo_85401.main := by
  intro d hd
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  refine ⟨{x | 0 < x i0}, EuclideanSpace.single i1 1, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (EuclideanSpace.proj i0).continuous
  · intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x i1) h
    simp at this
  · have : {l : ℝ | l • (EuclideanSpace.single i1 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) ∈
        {x : EuclideanSpace ℝ (Fin d) | 0 < x i0}} = ∅ := by
      ext l
      simp [h01]
    rw [this]
    simp
  · rintro ⟨C, hC⟩
    let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 2
    let φ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
    have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ : EuclideanSpace ℝ (Fin d) → ℝ) := φ.contDiff
    have hφd : Differentiable ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
      hφs.differentiable (by simp)
    set A : ℝ := ∫ x, (φ x) ^ 2 with hA
    set B : ℝ := ∫ x, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 with hB
    have hApos : 0 < A := by
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (φ x) ^ 2) :=
        φ.continuous.pow 2
      have hs : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => (φ x) ^ 2) :=
        φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
      refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun x => sq_nonneg _)
        (x := c) ?_
      have h1 : φ c = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
      show (φ c) ^ 2 ≠ 0
      rw [h1]
      norm_num
    -- choose the scale
    let R : ℝ := |C * B| / A + 1
    have hR1 : 1 ≤ R := by
      have : 0 ≤ |C * B| / A := div_nonneg (abs_nonneg _) hApos.le
      simp only [R]; linarith
    have hR0 : 0 < R := by linarith
    have hRA : C * B < R ^ 2 * A := by
      have e1 : R * A = |C * B| + A := by simp only [R]; field_simp
      have e2 : R * A ≤ R ^ 2 * A := by
        nlinarith [mul_nonneg (mul_nonneg hR0.le hApos.le) (sub_nonneg.mpr hR1)]
      have := le_abs_self (C * B)
      linarith
    have key := hC (fun x => φ (R⁻¹ • x)) (hφs.comp (contDiff_const_smul R⁻¹))
      (φ.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')) ?_
    · have e1 : ∫ x : EuclideanSpace ℝ (Fin d), (fun x => φ (R⁻¹ • x)) x ^ 2 =
          |(R⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| • A :=
        MeasureTheory.Measure.integral_comp_smul MeasureTheory.volume (fun y : EuclideanSpace ℝ (Fin d) => (φ y) ^ 2) R⁻¹
      have e2 : ∫ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (fun x => φ (R⁻¹ • x)) x‖ ^ 2 =
          R⁻¹ ^ 2 * (|(R⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| • B) := by
        simp only [Pre0Mo85401.fderiv_scale _ hφd]
        rw [MeasureTheory.integral_const_mul]
        congr 1
        exact MeasureTheory.Measure.integral_comp_smul MeasureTheory.volume
          (fun y : EuclideanSpace ℝ (Fin d) =>
            ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) y‖ ^ 2) R⁻¹
      rw [e1, e2] at key
      set K : ℝ := |(R⁻¹ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| with hK
      have hKpos : 0 < K := by
        rw [hK]; positivity
      simp only [smul_eq_mul] at key
      have h3 : K * (R ^ 2 * A) ≤ K * (C * B) := by
        have h4 : R ^ 2 * (K * A) ≤ R ^ 2 * (C * (R⁻¹ ^ 2 * (K * B))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        have h5 : R ^ 2 * (C * (R⁻¹ ^ 2 * (K * B))) = K * (C * B) := by
          field_simp
        nlinarith
      have := le_of_mul_le_mul_left h3 hKpos
      linarith
    · -- support
      have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin d) | 1 ≤ R⁻¹ * x i0} :=
        isClosed_le continuous_const (continuous_const.mul (EuclideanSpace.proj i0).continuous)
      have hsub : Function.support (fun x : EuclideanSpace ℝ (Fin d) => φ (R⁻¹ • x)) ⊆
          {x : EuclideanSpace ℝ (Fin d) | 1 ≤ R⁻¹ * x i0} := by
        intro x hx
        have hx' : R⁻¹ • x ∈ Function.support (φ : EuclideanSpace ℝ (Fin d) → ℝ) := hx
        rw [φ.support_eq, Metric.mem_ball, dist_eq_norm] at hx'
        have h6 := PiLp.norm_apply_le (R⁻¹ • x - c) i0
        have h7 : (R⁻¹ • x - c) i0 = R⁻¹ * x i0 - 2 := by simp [c]
        rw [h7, Real.norm_eq_abs] at h6
        have h8 := neg_abs_le (R⁻¹ * x i0 - 2)
        have h9 : (φ.rOut : ℝ) = 1 := rfl
        show 1 ≤ R⁻¹ * x i0
        linarith
      intro x hx
      have hx2 := closure_minimal hsub hclosed hx
      have hx3 : 1 ≤ R⁻¹ * x i0 := hx2
      show 0 < x i0
      by_contra hneg
      have : R⁻¹ * x i0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp hneg)
      linarith
