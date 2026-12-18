import OMAStatements.S_mo_176680
/-- Proper clique colourings are exactly injections Fin n → Fin x, counted by Fintype.card_embedding_eq. -/
theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  unfold OMA.S_mo_176680.properCliqueColourings
  have h : (Finset.univ.filter fun c : Fin n → Fin x => ∀ i j : Fin n, i ≠ j → c i ≠ c j)
      = Finset.univ.map ⟨fun e : Fin n ↪ Fin x => (e : Fin n → Fin x), DFunLike.coe_injective⟩ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hc
      exact ⟨⟨c, fun i j hij => by_contra fun h => hc i j h hij⟩, rfl⟩
    · rintro ⟨e, rfl⟩ i j hij
      exact e.injective.ne hij
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq]
  simp
