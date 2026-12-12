import OMAStatements.S_mo_484670
import Mathlib

/-- Mathlib's Laplacian quadratic form identity and kernel characterisations -/
theorem OMA.solution : type_of% @OMA.S_mo_484670.main := by
  intro V _ _ G _
  have hq : ∀ x : V → ℝ, dotProduct x ((G.lapMatrix ℝ).mulVec x) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) := by
    intro x
    rw [← Matrix.toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂']
    ring
  refine ⟨SimpleGraph.isSymm_lapMatrix ℝ G, fun x => ⟨hq x, ?_⟩,
    SimpleGraph.lapMatrix_mulVec_const_eq_zero G,
    fun x => SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_adj G, ?_⟩
  · rw [hq]
    positivity
  · intro hc x
    rw [SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    constructor
    · intro h
      obtain ⟨v0⟩ := hc.nonempty
      exact ⟨x v0, fun v => h v v0 (hc.preconnected v v0)⟩
    · rintro ⟨c, h⟩ i j _
      rw [h i, h j]
