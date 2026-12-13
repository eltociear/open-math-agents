import OMAStatements.S_mo_511033
import Mathlib

open Filter Topology in
/-- Expand b x y - b x0 y0 bilinearly around (x0, y0) and squeeze by a continuous seminorm expression vanishing at (x0, y0). -/
theorem OMA.solution : type_of% @OMA.S_mo_511033.main := by
  intro E F _ _ _ _ _ _ _ _ b P Q hP hQ hb
  rw [continuous_iff_continuousAt]
  rintro ⟨x0, y0⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hPc : Continuous (fun p : E × F => P (p.1 - x0)) :=
    hP.comp (continuous_fst.sub continuous_const)
  have hQc : Continuous (fun p : E × F => Q (p.2 - y0)) :=
    hQ.comp (continuous_snd.sub continuous_const)
  have hcont : Continuous (fun p : E × F =>
      P (p.1 - x0) * Q (p.2 - y0) + P x0 * Q (p.2 - y0) + P (p.1 - x0) * Q y0) :=
    ((hPc.mul hQc).add (continuous_const.mul hQc)).add (hPc.mul continuous_const)
  have hlim : Tendsto (fun p : E × F =>
      P (p.1 - x0) * Q (p.2 - y0) + P x0 * Q (p.2 - y0) + P (p.1 - x0) * Q y0)
      (𝓝 (x0, y0)) (𝓝 0) := by
    have h := hcont.tendsto (x0, y0)
    simp only [sub_self, map_zero, mul_zero, zero_mul, add_zero] at h
    exact h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) hlim
  have hexp : b p.1 p.2 - b x0 y0 =
      b (p.1 - x0) (p.2 - y0) + b x0 (p.2 - y0) + b (p.1 - x0) y0 := by
    simp only [map_sub, LinearMap.sub_apply]
    ring
  rw [hexp]
  calc ‖b (p.1 - x0) (p.2 - y0) + b x0 (p.2 - y0) + b (p.1 - x0) y0‖
      ≤ ‖b (p.1 - x0) (p.2 - y0)‖ + ‖b x0 (p.2 - y0)‖ + ‖b (p.1 - x0) y0‖ := norm_add₃_le
    _ ≤ P (p.1 - x0) * Q (p.2 - y0) + P x0 * Q (p.2 - y0) + P (p.1 - x0) * Q y0 :=
        add_le_add (add_le_add (hb _ _) (hb _ _)) (hb _ _)
