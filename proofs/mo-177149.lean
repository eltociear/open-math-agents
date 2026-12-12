import OMAStatements.S_mo_177149
import Mathlib

/-- `‖P‖ = ‖P ∘ P‖ ≤ ‖P‖ ^ 2` with `‖P‖ > 0`; `id - P` is again a projection -/
theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have key : ∀ P : E →L[ℝ] E, P.comp P = P → P ≠ 0 → (1 : ℝ) ≤ ‖P‖ := by
    intro P hP hP0
    have h1 : 1 * ‖P‖ ≤ ‖P‖ * ‖P‖ := by
      calc 1 * ‖P‖ = ‖P.comp P‖ := by rw [hP, one_mul]
        _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le P P
    have h2 : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    exact le_of_mul_le_mul_right h1 h2
  refine ⟨key, ?_, ?_⟩
  · intro P hP Q
    have hx : ∀ x : E, P (P x) = P x := fun x => by
      have h3 := DFunLike.congr_fun hP x
      simpa using h3
    have hQ : Q.comp Q = Q := by
      ext x
      simp [Q, hx]
    exact ⟨hQ, fun h => key Q hQ (sub_ne_zero.mpr (Ne.symm h))⟩
  · rintro P B hP ⟨m, hm⟩ hB
    exact (key (P m) (hP m) hm).trans (hB m)
