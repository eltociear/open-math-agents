import OMAStatements.S_mo_323430
import Mathlib

/-- Product instances give the topological clauses; a finitely generated abelian group is countable, but `ℕ → ℤ` is not (diagonal argument). -/
theorem OMA.solution : type_of% @OMA.S_mo_323430.main := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro hfg
  haveI : Module.Finite ℤ (ℕ → ℤ) := Module.Finite.iff_addGroup_fg.mpr hfg
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ (ℕ → ℤ)
  haveI : Countable (ℕ → ℤ) := hf.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → ℤ)
  obtain ⟨m, hm⟩ := hg (fun k => g k k + 1)
  have h := congrFun hm m
  simp at h
