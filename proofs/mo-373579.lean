import OMAStatements.S_mo_373579
/-- At q = -1 both one-sided limits agree, so the distributional derivative vanishes, while -2 log(-1) = -2πi ≠ 0 (ι = Unit, F = 1, bump test function). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373579.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have key := h Unit (-1) (by norm_num) 1 0 ((), ()) ((), ()) b b.contDiff b.hasCompactSupport
  have hsw : OMA.S_mo_373579.swap Unit = 1 := by
    unfold OMA.S_mo_373579.swap
    rw [show Equiv.prodComm Unit Unit = Equiv.refl _ from Subsingleton.elim _ _]
    exact Matrix.permMatrix_refl
  have hent : ∀ t : ℝ, t ≠ 0 →
      OMA.S_mo_373579.inverseR (ι := Unit) (-1) 1 t ((), ()) ((), ()) = -1 := by
    intro t ht
    unfold OMA.S_mo_373579.inverseR OMA.S_mo_373579.twist OMA.S_mo_373579.swapPower
    simp only [hsw]
    rcases lt_or_gt_of_ne ht with h1 | h1
    · simp [h1, Matrix.mul_apply]
    · simp [h1, not_lt.mpr h1.le, Matrix.mul_apply]
  have hint : MeasureTheory.Integrable (deriv b) :=
    (b.contDiff (n := 1)).continuous_deriv_one.integrable_of_hasCompactSupport
      b.hasCompactSupport.deriv
  have hz : ∫ x, deriv b x = 0 :=
    MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => ((b.contDiff (n := 1)).differentiable (by norm_num) x).hasDerivAt) hint
      ((b.contDiff (n := 0)).continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
  have hL : OMA.S_mo_373579.derivativePairing (-1) (1 : (OMA.S_mo_373579.TensorMatrix Unit)ˣ) 0
      ((), ()) ((), ()) b = 0 := by
    unfold OMA.S_mo_373579.derivativePairing
    have : (fun x : ℝ => deriv b x • OMA.S_mo_373579.inverseR (ι := Unit) (-1) 1 (x - 0)
        ((), ()) ((), ())) =ᵐ[MeasureTheory.volume] fun x => -((deriv b x : ℝ) : ℂ) := by
      have hs : ({0}ᶜ : Set ℝ) ∈ MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 0)
      filter_upwards [hs] with x hx
      rw [sub_zero, hent x hx]
      simp
    rw [MeasureTheory.integral_congr_ae this, MeasureTheory.integral_neg, integral_complex_ofReal,
      hz]
    simp
  rw [hL, hb0] at key
  have hs : OMA.S_mo_373579.swap Unit ((), ()) ((), ()) = 1 := by
    simp [hsw]
  rw [hs, Complex.log_neg_one] at key
  have := congrArg Complex.im key
  simp at this
