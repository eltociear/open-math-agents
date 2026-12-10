import OMAStatements.S_mo_220498
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_220498.main := by
  intro E F _ _ _ _ _ _ j A u f hcont hu hAu hf heq t h hh
  have key : HasDerivAt (fun r => ∫ s in r..r+h, j (u s)) (j (u (t+h)) - j (u t)) t := by
    have h1 : (fun r => ∫ s in r..r+h, j (u s)) =
        fun r => (∫ s in (0:ℝ)..r+h, j (u s)) - ∫ s in (0:ℝ)..r, j (u s) := by
      funext r
      rw [intervalIntegral.integral_interval_sub_left]
      all_goals exact hcont.intervalIntegrable _ _
    rw [h1]
    have d1 : HasDerivAt (fun r => ∫ s in (0:ℝ)..r, j (u s)) (j (u t)) t :=
      (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
    have d2 : HasDerivAt (fun r => ∫ s in (0:ℝ)..r+h, j (u s)) (j (u (t+h))) t :=
      HasDerivAt.comp_add_const t h (hcont.integral_hasStrictDerivAt 0 (t+h)).hasDerivAt
    exact d2.sub d1
  have hAt : IntervalIntegrable (fun s => A t (u s)) volume t (t+h) :=
    ⟨(A t).integrable_comp (hu t (t+h)).1, (A t).integrable_comp (hu t (t+h)).2⟩
  have e1 : A t (h⁻¹ • ∫ s in t..t+h, u s) = h⁻¹ • ∫ s in t..t+h, A t (u s) := by
    rw [map_smul, ContinuousLinearMap.intervalIntegral_comp_comm (A t) (hu t (t+h))]
  have e2 : (∫ s in t..t+h, (A s - A t) (u s)) =
      (∫ s in t..t+h, A s (u s)) - ∫ s in t..t+h, A t (u s) := by
    rw [← intervalIntegral.integral_sub (hAu t (t+h)) hAt]
    rfl
  have hval : h⁻¹ • (∫ s in t..t+h, f s) - A t (h⁻¹ • (∫ s in t..t+h, u s)) -
      h⁻¹ • (∫ s in t..t+h, (A s - A t) (u s)) = h⁻¹ • (j (u (t+h)) - j (u t)) := by
    rw [e1, e2, heq t (t+h)]
    simp only [smul_sub]
    abel
  rw [hval]
  exact key.const_smul h⁻¹
