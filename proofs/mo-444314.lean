import OMAStatements.S_mo_444314
import Mathlib

open Filter
open scoped NNReal Topology

namespace OMA.P_mo_444314

theorem part1 (X : ℕ → Type) [∀ i, MetricSpace (X i)]
    (exterior : ∀ i, Set (X i))
    (u : ∀ i, ℂ → X i) (z : ℕ → ℂ) (C : ℕ → ℝ≥0)
    (hLip : ∀ i, LipschitzOnWith (C i) (u i) (Metric.closedBall (z i) 1))
    (hC : Tendsto (fun i => (C i : ℝ)) atTop atTop)
    (hdeep : Tendsto (fun i => Metric.infDist (u i (z i)) (exterior i)) atTop atTop) (r : ℝ) :
    ∀ᶠ i in atTop,
      r < (C i : ℝ) ∧
      r < Metric.infDist (u i (z i)) (exterior i) ∧
      Set.MapsTo (OMA.S_mo_444314.rescale (u i) (z i) (C i))
        (Metric.closedBall 0 r) (exterior i)ᶜ := by
  have e1 := hC.eventually_gt_atTop (max r 1)
  have e2 := hdeep.eventually_gt_atTop r
  filter_upwards [e1, e2] with i h1 h2
  have hr : r < (C i : ℝ) := lt_of_le_of_lt (le_max_left _ _) h1
  have hC1 : 1 < (C i : ℝ) := lt_of_le_of_lt (le_max_right _ _) h1
  have hCpos : (0 : ℝ) < C i := by linarith
  refine ⟨hr, h2, ?_⟩
  intro w hw hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  set p := z i + w / ((C i : ℝ) : ℂ) with hp
  have hdist : dist p (z i) = ‖w‖ / C i := by
    rw [hp, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hCpos]
  have hpin : p ∈ Metric.closedBall (z i) 1 := by
    rw [Metric.mem_closedBall, hdist, div_le_one hCpos]
    linarith
  have hzin : z i ∈ Metric.closedBall (z i) 1 := Metric.mem_closedBall_self zero_le_one
  have hL := (hLip i).dist_le_mul p hpin (z i) hzin
  rw [hdist, mul_div_cancel₀ _ hCpos.ne'] at hL
  have hinf := Metric.infDist_le_dist_of_mem (x := u i (z i)) hmem
  have : Metric.infDist (u i (z i)) (exterior i) ≤ ‖w‖ := by
    rw [dist_comm] at hinf
    unfold OMA.S_mo_444314.rescale at hinf
    linarith
  linarith

end OMA.P_mo_444314

/-- Lipschitz bound: the rescaled ball of radius r stays within r of u(z), deep inside the neck;
the exterior point `inr ()` is isolated, so no limit can land there. -/
theorem OMA.solution : type_of% @OMA.S_mo_444314.main := by
  intro X _ exterior R neck u z C hLip hC hdeep
  have P1 := OMA.P_mo_444314.part1 X exterior u z C hLip hC hdeep
  refine ⟨P1, ?_⟩
  intro a bubble hb
  rintro _ ⟨w, rfl⟩
  rcases hbw : bubble w with c | ⟨⟩
  · exact ⟨c, rfl⟩
  · exfalso
    have ht := hb w
    rw [hbw] at ht
    have hopen : IsOpen (Set.range (Sum.inr : Unit → OMA.S_mo_444314.Cylinder ⊕ Unit)) :=
      isOpen_range_inr
    have e1 : ∀ᶠ i in atTop, OMA.S_mo_444314.splitView (exterior i) (neck i) (a i)
        (OMA.S_mo_444314.rescale (u i) (z i) (C i) w) ∈ Set.range (Sum.inr : Unit → OMA.S_mo_444314.Cylinder ⊕ Unit) :=
      ht (hopen.mem_nhds ⟨(), rfl⟩)
    have e2 := P1 ‖w‖
    obtain ⟨i, hi1, hi2⟩ := (e1.and e2).exists
    obtain ⟨⟨⟩, hu⟩ := hi1
    have hm := hi2.2.2 (show w ∈ Metric.closedBall 0 ‖w‖ by simp)
    unfold OMA.S_mo_444314.splitView at hu
    rw [dif_pos hm] at hu
    cases hu
