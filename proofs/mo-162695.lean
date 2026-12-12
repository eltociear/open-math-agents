import OMAStatements.S_mo_162695
/-- Neighbours of `v` lie outside its part; the degree sum of an independent set `S` counts edges
from `S` to its complement, which is at most (bipartite: exactly) the degree sum of the complement. -/
theorem OMA.solution : type_of% @OMA.S_mo_162695.main := by
  intro V _ _ G _ k c hpart
  classical
  set a : V → V → ℕ := fun v u => if G.Adj v u then 1 else 0 with ha
  have hdeg : ∀ v, G.degree v = ∑ u, a v u := by
    intro v
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  have hsymm : ∀ v u, a v u = a u v := by
    intro v u; simp only [ha, G.adj_comm]
  -- for an independent set S, degree sum over S = edges from S to the complement
  have hind : ∀ S : Finset V, (∀ v ∈ S, ∀ u ∈ S, ¬ G.Adj v u) →
      ∑ v ∈ S, G.degree v = ∑ v ∈ S, ∑ u ∈ Finset.univ.filter (fun u => u ∉ S), a v u := by
    intro S hS
    apply Finset.sum_congr rfl
    intro v hv
    rw [hdeg, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hu : u ∈ S
    · simp [hu, ha, hS v hv u hu]
    · simp [hu]
  have hswap : ∀ S T : Finset V, ∑ v ∈ S, ∑ u ∈ T, a v u = ∑ u ∈ T, ∑ v ∈ S, a u v := by
    intro S T
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; exact hsymm v u
  have hle : ∀ (T : Finset V) u, ∑ v ∈ T, a u v ≤ G.degree u := by
    intro T u
    rw [hdeg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v ⊆ Finset.univ.filter (fun u => ¬ c u = c v) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hpart v u hu h.symm
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => c u = c v)
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at hc
    omega
  · intro p
    set S := Finset.univ.filter (fun u => c u = p)
    have hS : ∀ v ∈ S, ∀ u ∈ S, ¬ G.Adj v u := by
      intro v hv u hu hadj
      simp only [S, Finset.mem_filter] at hv hu
      exact hpart v u hadj (hv.2.trans hu.2.symm)
    have hcomp : Finset.univ.filter (fun u => u ∉ S) = Finset.univ.filter (fun u => c u ≠ p) := by
      ext u; simp [S]
    rw [hind S hS, hcomp, hswap]
    exact Finset.sum_le_sum (fun u _ => hle S u)
  · intro c2 hc2
    set S := Finset.univ.filter (fun u => c2 u = 0)
    have hS : ∀ v ∈ S, ∀ u ∈ S, ¬ G.Adj v u := by
      intro v hv u hu hadj
      simp only [S, Finset.mem_filter] at hv hu
      exact hc2 v u hadj (hv.2.trans hu.2.symm)
    have hcomp : Finset.univ.filter (fun u => u ∉ S) = Finset.univ.filter (fun u => c2 u = 1) := by
      ext u; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hind S hS, hcomp, hswap]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hdeg]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => c2 v = 0)]
    have : ∑ v ∈ Finset.univ.filter (fun v => ¬ c2 v = 0), a u v = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hu
      have hv1 : c2 v = 1 := by omega
      simp [ha, show ¬ G.Adj u v from fun h => hc2 u v h (hu.trans hv1.symm)]
    rw [this, add_zero]
