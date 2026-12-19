import OMAStatements.S_mo_433666
import Mathlib

namespace OMA.P_mo_433666
open OMA.S_mo_433666

theorem frt (K : Type) [DivisionRing K] : FiniteRepresentationType K := by
  classical
  refine ⟨1, fun _ => ModuleCat.of K K, fun _ => ?_, fun M => ?_⟩
  · refine ⟨inferInstanceAs (Nontrivial K), fun U V hc => ?_⟩
    rcases Ideal.eq_bot_or_top (U : Ideal K) with h | h
    · exact Or.inl h
    · right
      have := hc.inf_eq_bot
      rw [show U = ⊤ from h, top_inf_eq] at this
      exact this
  · let b := Module.Basis.ofVectorSpace K M
    exact ⟨_, fun _ => 0, ⟨b.repr.trans (finsuppLequivDFinsupp K)⟩⟩

end OMA.P_mo_433666

/-- Counterexample R = ℝ: every module over the field ℝᵐᵒᵖ is free, so it has finite representation type, but ℝᵐᵒᵖ is uncountable and admits no injection into ℕ. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433666.main) := by
  intro h
  obtain ⟨number, _, _, _⟩ := h ℝ (OMA.P_mo_433666.frt ℝᵐᵒᵖ)
  have hinj : Function.Injective (fun x : ℝ => number (MulOpposite.op x)) :=
    number.injective.comp MulOpposite.op_injective
  have := hinj.countable
  exact Cardinal.not_countable_real Set.countable_univ
