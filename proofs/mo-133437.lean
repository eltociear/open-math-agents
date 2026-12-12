import OMAStatements.S_mo_133437
import Mathlib

/-- The product is the ultrafilter bind of ω with the pushforwards of ω' along k ↦ (k, ·); a finite set has finite fibres, which are not in the free ultrafilter ω', so the set of good k is empty. -/
theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' hω hω'
  have hfin : ∀ (u : Ultrafilter ℕ), (∀ n : ℕ, ({n} : Set ℕ) ∉ u) →
      ∀ S : Set ℕ, S.Finite → S ∉ u := by
    intro u hu S hS hmem
    rw [← Set.biUnion_of_singleton S] at hmem
    obtain ⟨n, -, hn⟩ := (Ultrafilter.finite_biUnion_mem_iff hS).mp hmem
    exact hu n hn
  let U : Ultrafilter (ℕ × ℕ) := Ultrafilter.bind ω (fun k => ω'.map (Prod.mk k))
  have hU : ∀ A : Set (ℕ × ℕ), A ∈ U ↔ {k : ℕ | {n : ℕ | (k, n) ∈ A} ∈ ω'} ∈ ω :=
    fun A => Iff.rfl
  refine ⟨U, hU, fun F hF hFU => ?_⟩
  rw [hU] at hFU
  have hempty : {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hfin ω' hω' _ (hF.preimage (f := Prod.mk k) (fun n₁ _ n₂ _ h => (Prod.mk.inj h).2))
  rw [hempty] at hFU
  exact hfin ω hω ∅ Set.finite_empty hFU
