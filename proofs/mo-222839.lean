import OMAStatements.S_mo_222839
import Mathlib

/-- Nakayama's lemma in the form `N' ≤ N ⊔ I • N' → N' ≤ N` for `I` inside the Jacobson radical -/
theorem OMA.solution : type_of% @OMA.S_mo_222839.main := by
  intro R M _ _ _ _ _ x h
  refine top_le_iff.mp
    (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (IsLocalRing.maximalIdeal_le_jacobson _) h.ge)
