import OMAStatements.S_mo_262884
import Mathlib

/-- Both lifting classes are polars of the same relation, so the Galois-connection identities hold formally. -/
theorem OMA.solution : type_of% @OMA.S_mo_262884.main := by
  intro C _ S T
  refine ⟨⟨fun h g hg f hf => h hf g hg, fun h f hf g hg => h hg f hf⟩, ?_, ?_⟩
  · ext f
    exact ⟨fun hf g hg => hf g (fun f' hf' => hf' g hg), fun hf g hg => hg f hf⟩
  · ext g
    exact ⟨fun hg f hf => hg f (fun g' hg' => hg' f hf), fun hg f hf => hf g hg⟩
