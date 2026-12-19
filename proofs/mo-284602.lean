import OMAStatements.S_mo_284602
import Mathlib
namespace OMA.P_mo_284602
open Filter Function.Periodic Complex
open scoped Topology Real

theorem im_inv_pos {q : ℂ} (hq : q ≠ 0) (hq1 : q ∈ Metric.ball (0 : ℂ) 1) :
    0 < (invQParam 1 q).im := by
  rw [im_invQParam]
  have hl : Real.log ‖q‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hq) (by simpa using hq1)
  have hc : -(1 : ℝ) / (2 * π) < 0 := by
    have := Real.pi_pos
    apply div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact mul_pos_of_neg_of_neg hc hl

theorem ev_im : ∀ᶠ z in comap Complex.im atTop, 0 < z.im :=
  Filter.eventually_comap.mpr ((eventually_gt_atTop 0).mono fun _ hr _ hz => hz ▸ hr)

theorem tendsto_F (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) := by
  have hc : ContinuousAt F 0 :=
    (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).continuousAt
  exact hc.tendsto.comp ((qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds)
end OMA.P_mo_284602

open Filter Function.Periodic Complex Topology in
/-- Forward: F = cuspFunction 1 f (Mathlib's removable-singularity lemma for periodic bounded functions); the rest is the q-parameter mapping the upper half-plane onto the punctured disc, continuity at 0, and Complex.hasSum_taylorSeries_on_ball. -/
theorem OMA.solution : type_of% @OMA.S_mo_284602.main := by
  refine ⟨fun f => ⟨fun ⟨hper, hdiff, hbd⟩ => ?_, fun ⟨F, hF, hf⟩ => ?_⟩, fun F hF => ⟨?_, ?_, ?_⟩⟩
  · have hhol : ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ f z :=
      OMA.P_mo_284602.ev_im.mono fun z hz => hdiff z hz
    refine ⟨cuspFunction 1 f, fun q hq => ?_, funext fun z => (eq_cuspFunction one_ne_zero hper z).symm⟩
    by_cases h0 : q = 0
    · subst h0
      exact (differentiableAt_cuspFunction_zero one_pos hper hhol hbd).differentiableWithinAt
    · have := differentiableAt_cuspFunction one_ne_zero hper
        (hdiff _ (OMA.P_mo_284602.im_inv_pos h0 hq))
      rw [qParam_right_inv one_ne_zero h0] at this
      exact this.differentiableWithinAt
  · subst hf
    refine ⟨fun z => ?_, fun z hz => ?_, (OMA.P_mo_284602.tendsto_F F hF).isBigO_one ℝ⟩
    · simp only [Function.comp, qParam, Complex.ofReal_one, div_one, mul_add, mul_one,
        Complex.exp_add, Complex.exp_two_pi_mul_I]
    · have hq : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa using norm_qParam_lt_one one_pos hz
      exact (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hq)).comp z
        (differentiable_qParam z)
  · exact OMA.P_mo_284602.tendsto_F F hF
  · intro z hz
    have hq : qParam 1 z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa using norm_qParam_lt_one one_pos hz
    simpa [smul_eq_mul, mul_assoc] using Complex.hasSum_taylorSeries_on_ball hF hq
  · intro G hG hFG
    have hne : ∀ q ∈ Metric.ball (0 : ℂ) 1, q ≠ 0 → F q = G q := by
      intro q hq h0
      have := hFG _ (OMA.P_mo_284602.im_inv_pos h0 hq)
      rwa [qParam_right_inv one_ne_zero h0] at this
    intro q hq
    by_cases h0 : q = 0
    · subst h0
      have hb : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.isOpen_ball.mem_nhds hq
      have hcF := (hF.differentiableAt hb).continuousAt
      have hcG := (hG.differentiableAt hb).continuousAt
      have h1 : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) := tendsto_nhdsWithin_of_tendsto_nhds hcF.tendsto
      have h2 : Tendsto F (𝓝[≠] 0) (𝓝 (G 0)) := by
        refine (tendsto_nhdsWithin_of_tendsto_nhds hcG.tendsto).congr' ?_
        filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with r hr hr0
        exact (hne r hr hr0).symm
      exact tendsto_nhds_unique h1 h2
    · exact hne q hq h0
