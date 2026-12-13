import OMAStatements.S_mo_110633
import Mathlib

/-- Separate `v x < u x` by a real `r` and use the two semicontinuity conditions; the indicator of `{0}` is the counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  have open1 : ∀ (X : Type) [TopologicalSpace X] (u v : X → ℝ), LowerSemicontinuous u →
      UpperSemicontinuous v → IsOpen {x : X | v x < u x} := by
    intro X _ u v hu hv
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨r, hr1, hr2⟩ := exists_between (show v x < u x from hx)
    filter_upwards [hv x r hr1, hu x r hr2] with y h1 h2
    exact lt_trans h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro X _ u v hu hv
    exact ⟨open1 X u v hu hv, fun x hx => max_eq_left (le_of_lt hx)⟩
  · intro X _ u v u_k hk hv hle
    refine ⟨fun k => open1 X (u_k k) v (hk k).lowerSemicontinuous hv, ?_⟩
    intro x hx
    rw [Set.mem_iInter]
    intro k
    exact lt_of_lt_of_le hx (hle k x)
  · refine ⟨Set.indicator {0} 1, 0, ?_, upperSemicontinuous_const, ?_⟩
    · exact isClosed_singleton.upperSemicontinuous_indicator zero_le_one
    · have hset : {x : ℝ | (0 : ℝ → ℝ) x < Set.indicator ({0} : Set ℝ) 1 x} = {0} := by
        ext x
        by_cases hx : x = 0
        · simp [hx]
        · simp [hx]
      rw [hset]
      exact not_isOpen_singleton 0
