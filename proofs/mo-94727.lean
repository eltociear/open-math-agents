import OMAStatements.S_mo_94727
import Mathlib

namespace OMA.P94727
open OMA.S_mo_94727 MeasureTheory Filter Topology

lemma edge_int (g : Plane → Plane) (hg : ContDiff ℝ 1 g) (p τ : Plane) (s : ℝ) (hs : 0 ≤ s) :
    ∫ t in Set.Icc 0 s, inner ℝ τ (fderiv ℝ g (p + t • τ) τ) =
      inner ℝ τ (g (p + s • τ)) - inner ℝ τ (g p) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => inner ℝ τ (g (p + t • τ)))
      (inner ℝ τ (fderiv ℝ g (p + t • τ) τ)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => p + t • τ) τ t := by
      simpa using ((hasDerivAt_id t).smul_const τ).const_add p
    have h2 := ((hg.differentiable one_ne_zero) (p + t • τ)).hasFDerivAt.comp_hasDerivAt t h1
    exact ((innerSL ℝ τ).hasFDerivAt).comp_hasDerivAt t h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · apply Continuous.intervalIntegrable
    have hc := hg.continuous_fderiv one_ne_zero
    exact continuous_const.inner
      ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const)

lemma fv_eq (S : Square) (g : Plane → Plane) (hg : ContDiff ℝ 1 g) :
    S.firstVariation g = ∑ i : Fin 4,
      (inner ℝ (S.edgeTangent i) (g (S.edgeStart i + S.side • S.edgeTangent i)) -
        inner ℝ (S.edgeTangent i) (g (S.edgeStart i))) := by
  unfold Square.firstVariation Square.edgePoint
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact edge_int g hg _ _ _ S.side_pos.le

lemma far (S : Square) (w : Plane) (hw : w = S.side • S.u ∨ w = S.side • S.v ∨
    w = S.side • S.v + S.side • S.u) : S.side ≤ ‖w‖ := by
  have hs := S.side_pos
  rcases hw with rfl | rfl | rfl
  · rw [norm_smul, S.norm_u, Real.norm_eq_abs, abs_of_pos hs, mul_one]
  · rw [norm_smul, S.norm_v, Real.norm_eq_abs, abs_of_pos hs, mul_one]
  · have h := norm_add_sq_real (S.side • S.v) (S.side • S.u)
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm, S.orthogonal,
      norm_smul, norm_smul, S.norm_u, S.norm_v, Real.norm_eq_abs, abs_of_pos hs] at h
    nlinarith [norm_nonneg (S.side • S.v + S.side • S.u)]

/-- For a bump at the first corner of radius `≤ side`, the first variation is `-1`. -/
lemma fv_bump (S : Square) (b : ContDiffBump S.corner) (hb : b.rOut ≤ S.side) :
    S.firstVariation (fun x => b x • S.u) = -1 := by
  have hg : ContDiff ℝ 1 (fun x => b x • S.u) := b.contDiff.smul contDiff_const
  rw [fv_eq S _ hg]
  have hz : ∀ w : Plane, S.side ≤ ‖w‖ → b (S.corner + w) • S.u = 0 := by
    intro w hw
    rw [b.zero_of_le_dist, zero_smul]
    rw [dist_eq_norm, add_sub_cancel_left]; linarith
  have h1 : b S.corner = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp only [Fin.sum_univ_four, Square.edgeStart, Square.edgeTangent, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.cons_val_succ, Matrix.tail_cons]
  have e0 : b (S.corner + S.side • S.u) • S.u = 0 := hz _ (far S _ (Or.inl rfl))
  have e1 : b (S.corner + S.side • S.v) • S.u = 0 := hz _ (far S _ (Or.inr (Or.inl rfl)))
  have e2 : b (S.corner + S.side • S.v + S.side • S.u) • S.u = 0 := by
    rw [add_assoc]; exact hz _ (far S _ (Or.inr (Or.inr rfl)))
  have e3 : b (S.corner + S.side • S.u + S.side • S.v) • S.u = 0 := by
    rw [add_assoc, add_comm (S.side • S.u)]; exact hz _ (far S _ (Or.inr (Or.inr rfl)))
  simp only [e0, e1, e2, e3, h1, one_smul, inner_zero_right, real_inner_self_eq_norm_sq, S.norm_u,
    real_inner_comm S.u S.v, S.orthogonal]
  norm_num

lemma point_null (S : Square) : S.lengthMeasure {S.corner} = 0 := by
  unfold Square.lengthMeasure
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hm : Measurable (S.edgePoint i) := by
    unfold Square.edgePoint; fun_prop
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have hτ : S.edgeTangent i ≠ 0 := by
    intro h
    have : ‖S.edgeTangent i‖ = 1 := by
      fin_cases i <;> simp [Square.edgeTangent, S.norm_u, S.norm_v]
    rw [h, norm_zero] at this; norm_num at this
  have hsub : (S.edgePoint i ⁻¹' {S.corner}).Subsingleton := by
    intro t₁ h₁ t₂ h₂
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Square.edgePoint] at h₁ h₂
    have : t₁ • S.edgeTangent i = t₂ • S.edgeTangent i := by
      rw [← add_right_inj (S.edgeStart i), h₁, h₂]
    exact smul_left_injective ℝ hτ this
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans (hsub.measure_zero _).le)

/-- Bumps at the corner with radius `side / (n + 2)`. -/
noncomputable def bump (S : Square) (n : ℕ) : ContDiffBump S.corner where
  rIn := S.side / (n + 2) / 2
  rOut := S.side / (n + 2)
  rIn_pos := by have := S.side_pos; positivity
  rIn_lt_rOut := by have := S.side_pos; have : 0 < S.side / (n + 2) := by positivity
                    linarith

end OMA.P94727

open OMA.P94727 OMA.S_mo_94727 MeasureTheory Filter Topology in
/-- The first variation of a square has an atom at each corner: bumps shrinking to a corner
have first variation `-1`, while `∫ ⟨g, H⟩` tends to `0` by dominated convergence. -/
theorem OMA.solution : type_of% @OMA.S_mo_94727.main := by
  intro S
  rintro ⟨H, hH, hfv⟩
  have hs := S.side_pos
  set μ := S.lengthMeasure
  have hrout : ∀ n : ℕ, (bump S n).rOut ≤ S.side := by
    intro n
    show S.side / (n + 2) ≤ S.side
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hone : ∀ n : ℕ, ∫ x, inner ℝ ((bump S n) x • S.u) (H x) ∂μ = 1 := by
    intro n
    have h := hfv (fun x => (bump S n) x • S.u) ((bump S n).contDiff.smul contDiff_const)
      ((bump S n).hasCompactSupport.smul_right)
    rw [fv_bump S _ (hrout n)] at h
    linarith
  have hlim := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => inner ℝ ((bump S n) x • S.u) (H x)) (f := fun _ => (0 : ℝ))
    (fun x => ‖H x‖)
    (fun n => (((bump S n).continuous.smul continuous_const).aestronglyMeasurable).inner
      hH.aestronglyMeasurable)
    hH.norm
    (fun n => Eventually.of_forall (fun x => by
      simp only [real_inner_smul_left, Real.norm_eq_abs, abs_mul]
      have h1 : |(bump S n) x| ≤ 1 := by
        rw [abs_of_nonneg (bump S n).nonneg]; exact (bump S n).le_one
      have h2 : |inner ℝ S.u (H x)| ≤ ‖H x‖ := by
        have := abs_real_inner_le_norm S.u (H x); rwa [S.norm_u, one_mul] at this
      calc |(bump S n) x| * |inner ℝ S.u (H x)| ≤ 1 * ‖H x‖ :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = ‖H x‖ := one_mul _))
    (by
      have hae : ∀ᵐ x ∂μ, x ≠ S.corner := by
        rw [ae_iff]; simpa using point_null S
      filter_upwards [hae] with x hx
      have hd : 0 < dist x S.corner := dist_pos.2 hx
      obtain ⟨N, hN⟩ := exists_nat_gt (S.side / dist x S.corner)
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
      have hle : (bump S n).rOut ≤ dist x S.corner := by
        show S.side / (n + 2) ≤ dist x S.corner
        rw [div_lt_iff₀ hd] at hN
        rw [div_le_iff₀ (by positivity)]
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      simp [(bump S n).zero_of_le_dist hle])
  simp only [hone, integral_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
