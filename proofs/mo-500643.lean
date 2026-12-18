import OMAStatements.S_mo_500643
namespace OMA.P_mo_500643
open MeasureTheory Metric
open scoped ENNReal
open OMA.S_mo_500643

noncomputable def g (y : Plane) : ℝ≥0∞ := ENNReal.ofReal (1 / ‖y‖ ^ 2)

lemma g_meas : Measurable g := by
  unfold g; fun_prop

lemma g_two (y : Plane) : g ((2 : ℝ) • y) = ENNReal.ofReal (1 / 4) * g y := by
  unfold g
  rw [← ENNReal.ofReal_mul (by norm_num), norm_smul, Real.norm_two]
  congr 1
  rcases eq_or_ne ‖y‖ 0 with h | h
  · rw [h]; simp
  · field_simp; ring

lemma scale (r : ℝ) :
    ∫⁻ y in ball (0 : Plane) (2 * r), g y = ∫⁻ y in ball (0 : Plane) r, g y := by
  set F := (ball (0 : Plane) (2 * r)).indicator g with hF
  have hFm : Measurable F := g_meas.indicator measurableSet_ball
  have h1 : ∫⁻ y, F ((2 : ℝ) • y) = ENNReal.ofReal (1 / 4) * ∫⁻ y in ball (0 : Plane) r, g y := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul _
      (g_meas.indicator measurableSet_ball)]
    congr 1
    funext y
    have hmem : (2 : ℝ) • y ∈ ball (0 : Plane) (2 * r) ↔ y ∈ ball (0 : Plane) r := by
      simp only [mem_ball_zero_iff, norm_smul, Real.norm_two]
      constructor <;> intro h <;> linarith
    by_cases hy : y ∈ ball (0 : Plane) r
    · rw [hF, Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, g_two]
    · rw [hF, Set.indicator_of_notMem (fun h => hy (hmem.mp h)), Set.indicator_of_notMem hy,
        mul_zero]
  have h2 : ∫⁻ y, F ((2 : ℝ) • y) = ENNReal.ofReal (1 / 4) * ∫⁻ y in ball (0 : Plane) (2 * r), g y := by
    rw [← lintegral_map hFm (measurable_const_smul (2 : ℝ)),
      Measure.map_addHaar_smul volume (two_ne_zero), lintegral_smul_measure,
      finrank_euclideanSpace_fin, hF, lintegral_indicator measurableSet_ball]
    norm_num
  rw [h2] at h1
  exact (ENNReal.mul_right_inj (by norm_num) ENNReal.ofReal_ne_top).mp h1

lemma infinite (r : ℝ) (hr : 0 < r) : ∫⁻ y in ball (0 : Plane) r, g y = ∞ := by
  by_contra hfin
  have hsplit := lintegral_inter_add_sdiff (μ := volume) g (ball (0 : Plane) (2 * r))
    (measurableSet_ball (x := (0 : Plane)) (ε := r))
  rw [Set.inter_eq_right.mpr (ball_subset_ball (by linarith)), scale] at hsplit
  set S := ball (0 : Plane) (2 * r) \ ball (0 : Plane) r with hS
  have hpos : 0 < volume S := by
    have hsub : {y : Plane | r < ‖y‖ ∧ ‖y‖ < 2 * r} ⊆ S := by
      intro y hy
      simp only [Set.mem_setOf_eq] at hy
      simp only [hS, Set.mem_diff, mem_ball_zero_iff]
      exact ⟨hy.2, by linarith [hy.1]⟩
    have hopen : IsOpen {y : Plane | r < ‖y‖ ∧ ‖y‖ < 2 * r} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hne : ({y : Plane | r < ‖y‖ ∧ ‖y‖ < 2 * r}).Nonempty := by
      refine ⟨EuclideanSpace.single 0 ((3 / 2 : ℝ) * r), ?_⟩
      simp only [Set.mem_setOf_eq, EuclideanSpace.norm_single, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 3 / 2 * r)]
      constructor <;> linarith
    exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono hsub)
  have hlow : ENNReal.ofReal (1 / (4 * r ^ 2)) * volume S ≤ ∫⁻ y in S, g y := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
    intro y hy
    simp only [hS, Set.mem_diff, mem_ball_zero_iff, not_lt] at hy
    unfold g
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 < ‖y‖ := lt_of_lt_of_le hr hy.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hy.1, hy.2]
  have hb : ∫⁻ y in S, g y = 0 := by
    exact (ENNReal.add_right_inj hfin).mp (hsplit.trans (add_zero _).symm)
  rw [hb] at hlow
  have : 0 < ENNReal.ofReal (1 / (4 * r ^ 2)) * volume S :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hpos.ne'
  exact absurd (le_zero_iff.mp hlow) this.ne'

end OMA.P_mo_500643

/-- Disproof: for f = indicator of the ball of radius 1/2 the kernel 1/|y|^2 is not locally
integrable in the plane, so the potential is infinite on a ball and the left side is ∞. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500643.main) := by
  rintro ⟨C, hC, h⟩
  set f : OMA.S_mo_500643.Plane → ℂ :=
    (Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2)).indicator (fun _ => (1 : ℂ)) with hf
  have hfm : Measurable f := measurable_const.indicator measurableSet_ball
  have hmem : ∀ p : ENNReal, MeasureTheory.MemLp f p MeasureTheory.volume := fun p =>
    MeasureTheory.memLp_indicator_const p measurableSet_ball _ (Or.inr (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)).ne)
  have hf3 : (fun x => ‖f x‖ ^ 3) =
      (Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2)
    · rw [hf, Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
    · rw [hf, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  have hsupp : ∀ t s, f t ≠ 0 → f s ≠ 0 → ‖t‖ ^ 2 + ‖s‖ ^ 2 ≤ 1 := by
    intro t s ht hs
    have ht' : t ∈ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2) := by
      by_contra hc; exact ht (by rw [hf, Set.indicator_of_notMem hc])
    have hs' : s ∈ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2) := by
      by_contra hc; exact hs (by rw [hf, Set.indicator_of_notMem hc])
    rw [mem_ball_zero_iff] at ht' hs'
    nlinarith [norm_nonneg t, norm_nonneg s]
  have H := h f hfm (hmem ⊤).eLpNorm_lt_top hsupp
  rw [hf3] at H
  have hpot : ∀ x ∈ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 4),
      OMA.S_mo_500643.potential f x = ⊤ := by
    intro x hx
    apply top_unique
    rw [← OMA.P_mo_500643.infinite (1 / 4) (by norm_num)]
    unfold OMA.S_mo_500643.potential
    refine le_trans (le_of_eq ?_) (MeasureTheory.setLIntegral_le_lintegral (Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 4)) _)
    apply MeasureTheory.setLIntegral_congr_fun measurableSet_ball
    intro y hy
    have hxy : x - y ∈ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2) := by
      rw [mem_ball_zero_iff] at hx hy ⊢
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
        _ < 1 / 2 := by linarith
    have hfv : f (x - y) = 1 := by rw [hf]; exact Set.indicator_of_mem hxy _
    show OMA.P_mo_500643.g y = ENNReal.ofReal (‖f (x - y)‖ ^ 3 / ‖y‖ ^ 2)
    rw [hfv]; simp [OMA.P_mo_500643.g]
  have hess : essSup (OMA.S_mo_500643.potential f) MeasureTheory.volume = ⊤ := by
    by_contra hne
    have hae := ENNReal.ae_le_essSup (OMA.S_mo_500643.potential f)
      (μ := MeasureTheory.volume)
    have h2 : ∀ᵐ x ∂MeasureTheory.volume, x ∉ Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 4) :=
      hae.mono (fun x hx hxb => by rw [hpot x hxb] at hx; exact hne (top_le_iff.mp hx))
    rw [MeasureTheory.ae_iff] at h2
    simp only [not_not, Set.setOf_mem_eq] at h2
    exact (Metric.measure_ball_pos MeasureTheory.volume (0 : OMA.S_mo_500643.Plane)
      (by norm_num : (0 : ℝ) < 1 / 4)).ne' h2
  have h1 : MeasureTheory.eLpNorm
      ((Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2)).indicator (fun _ => (1 : ℝ))) 1
      MeasureTheory.volume ≠ 0 := by
    rw [MeasureTheory.eLpNorm_indicator_const measurableSet_ball one_ne_zero ENNReal.one_ne_top]
    simpa using (Metric.measure_ball_pos MeasureTheory.volume (0 : OMA.S_mo_500643.Plane)
      (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  rw [hess, ENNReal.mul_top h1, top_le_iff] at H
  have hfin : C * MeasureTheory.eLpNorm f 3 MeasureTheory.volume ^ 3 *
      MeasureTheory.eLpNorm
        ((Metric.ball (0 : OMA.S_mo_500643.Plane) (1 / 2)).indicator (fun _ => (1 : ℝ))) 3
        MeasureTheory.volume < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top (hmem 3).eLpNorm_lt_top))
      (MeasureTheory.memLp_indicator_const 3 measurableSet_ball _
        (Or.inr (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)).ne)).eLpNorm_lt_top
  exact hfin.ne H
