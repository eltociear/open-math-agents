import OMAStatements.S_mo_465941
import Mathlib

/-- Product rule for the continuous bilinear form, then symmetry merges the two terms. -/
theorem OMA.solution : type_of% @OMA.S_mo_465941.main := by
  intro E _ _ b u u' t hsym hu
  have h := b.hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hu)
  have h2 : HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t := by
    have e : 2 * b u' (u t) = b (u t) u' + b u' (u t) := by
      rw [hsym (u t) u']; ring
    rw [e]; exact h
  exact ⟨h2, by rw [h2.deriv]; ring⟩
