import OMAStatements.S_mo_445379
import Mathlib.Tactic.Ring

namespace OMA.P_mo_445379
open OMA.S_mo_445379

/-- The form with xz = -1, yw = 1 pairs to zero with every complex tangent pair. -/
noncomputable def bad : Form := ⟨0, -1, 0, 0, 1, 0⟩

theorem period_bad (l : List Patch) : period bad l = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [period, ih, add_zero]
    have : (fun p => value bad (c.u p) (c.v p)) = fun _ => 0 := by
      funext p
      rw [c.cr p]
      simp only [value, bad]
      ring
    exact this ▸ c.zero

end OMA.P_mo_445379

/-- The form b with xz = -1, yw = 1 has value 0 on every pair (u, Ju), so every period vanishes while cup alpha b = -1. -/
theorem OMA.solution : type_of% @OMA.S_mo_445379.main := by
  intro l h
  have h1 := h OMA.P_mo_445379.bad
  rw [OMA.P_mo_445379.period_bad] at h1
  simp [OMA.S_mo_445379.cup, OMA.S_mo_445379.alpha, OMA.P_mo_445379.bad] at h1
