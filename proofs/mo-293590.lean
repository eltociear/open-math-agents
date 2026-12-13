import OMAStatements.S_mo_293590
import Mathlib

/-- the fixed-point set is an intersection of equalizers of continuous maps into a T2 space -/
theorem OMA.solution : type_of% @OMA.S_mo_293590.main := by
  intro G X _ _ _ _ _
  have h : IsClosed {x : X | ∀ g : G, g • x = x} := by
    have h0 : {x : X | ∀ g : G, g • x = x} = ⋂ g : G, {x | g • x = x} := by
      ext x; simp
    rw [h0]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact ⟨h, fun _ => h.isCompact⟩
