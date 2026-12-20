import OMAStatements.S_mo_206075

namespace OMA.P_mo_206075
open Submodule

lemma step {k V : Type} [Field k] [AddCommGroup V] [Module k V] (K P Q : Submodule k V)
    (hPQ : P ≤ Q) (B T : Set V) (hBT : B ⊆ T) (hT : LinearIndepOn k id T)
    (hB : span k B = K ⊓ P) (hTs : span k T = P) :
    ∃ B' T' : Set V, B ⊆ B' ∧ T ⊆ T' ∧ B' ⊆ T' ∧ LinearIndepOn k id T' ∧
      span k B' = K ⊓ Q ∧ span k T' = Q := by
  have hBi : LinearIndepOn k id B := hT.mono hBT
  have hBsub : B ⊆ ((K ⊓ Q : Submodule k V) : Set V) := fun x hx =>
    inf_le_inf_left K hPQ (hB ▸ subset_span hx)
  obtain ⟨B', hB'Q, hBB', hQB', hB'i⟩ := exists_linearIndepOn_id_extension hBi hBsub
  have hspanB' : span k B' = K ⊓ Q :=
    le_antisymm (span_le.mpr hB'Q) (fun x hx => hQB' hx)
  have hdisj : Disjoint (span k B) (span k (B' \ B)) :=
    ((linearIndepOn_id_union_iff Set.disjoint_sdiff_right).mp
      (by rwa [Set.union_sdiff_cancel hBB'])).2.2
  have hTC : LinearIndepOn k id (T ∪ (B' \ B)) := by
    refine hT.id_union (hB'i.mono Set.sdiff_subset) ?_
    rw [hTs, Submodule.disjoint_def]
    intro v hvP hvC
    have hvK : v ∈ K := by
      have : v ∈ span k B' := span_mono Set.sdiff_subset hvC
      rw [hspanB'] at this
      exact (Submodule.mem_inf.mp this).1
    have hvB : v ∈ span k B := by rw [hB]; exact Submodule.mem_inf.mpr ⟨hvK, hvP⟩
    exact Submodule.disjoint_def.mp hdisj v hvB hvC
  have hTCQ : T ∪ (B' \ B) ⊆ (Q : Set V) := Set.union_subset
    (fun x hx => hPQ (hTs ▸ subset_span hx))
    (fun x hx => (Submodule.mem_inf.mp (hB'Q hx.1)).2)
  obtain ⟨T', hT'Q, hTCT', hQT', hT'i⟩ := exists_linearIndepOn_id_extension hTC hTCQ
  refine ⟨B', T', hBB', fun x hx => hTCT' (Or.inl hx), ?_, hT'i, hspanB',
    le_antisymm (span_le.mpr hT'Q) (fun x hx => hQT' hx)⟩
  intro x hx
  by_cases hxB : x ∈ B
  · exact hTCT' (Or.inl (hBT hxB))
  · exact hTCT' (Or.inr ⟨hx, hxB⟩)

lemma top_level {k V : Type} [Field k] [AddCommGroup V] [Module k V] (K G : Submodule k V)
    (B T : Set V) (hB : span k B = K ⊓ G) (hTs : span k T = G) :
    span k (B ∩ (G : Set V)) = K ⊓ G ∧ span k (T ∩ (G : Set V)) = G := by
  have h1 : B ⊆ (G : Set V) := fun x hx =>
    (Submodule.mem_inf.mp (hB ▸ subset_span hx : x ∈ K ⊓ G)).2
  have h2 : T ⊆ (G : Set V) := fun x hx => hTs ▸ subset_span hx
  rw [Set.inter_eq_left.mpr h1, Set.inter_eq_left.mpr h2]
  exact ⟨hB, hTs⟩

end OMA.P_mo_206075

open Submodule OMA.P_mo_206075 in
/-- Build B_i ⊆ T_i inductively: extend B_{i-1} to a basis of ker f ⊓ F_i, then extend T_{i-1} ∪ (B_i \ B_{i-1}) (independent since the new vectors meet F_{i-1} only in span B_{i-1}) to a basis of F_i. -/
theorem OMA.solution : type_of% @OMA.S_mo_206075.main := by
  intro k V W _ _ _ _ _ f F n hF hn
  have main : ∀ i, ∃ B T : Set V, B ⊆ T ∧ LinearIndepOn k id T ∧
      span k B = LinearMap.ker f ⊓ F i ∧ span k T = F i ∧
      ∀ j ≤ i, span k (B ∩ (F j : Set V)) = LinearMap.ker f ⊓ F j ∧
        span k (T ∩ (F j : Set V)) = F j := by
    intro i
    induction i with
    | zero =>
      obtain ⟨B', T', -, -, hBT', hT', hB', hT's⟩ := step (LinearMap.ker f) ⊥ (F 0) bot_le
        ∅ ∅ (subset_refl _) (linearIndepOn_empty _ _) (by simp) (by simp)
      refine ⟨B', T', hBT', hT', hB', hT's, ?_⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      exact top_level _ _ B' T' hB' hT's
    | succ i ih =>
      obtain ⟨B, T, hBT, hT, hB, hTs, hj⟩ := ih
      obtain ⟨B', T', hBB', hTT', hBT', hT', hB', hT's⟩ :=
        step (LinearMap.ker f) (F i) (F (i+1)) (hF (Nat.le_succ i)) B T hBT hT hB hTs
      refine ⟨B', T', hBT', hT', hB', hT's, ?_⟩
      intro j hj'
      rcases Nat.lt_or_eq_of_le hj' with hlt | rfl
      · obtain ⟨h1, h2⟩ := hj j (by omega)
        constructor
        · apply le_antisymm
          · apply span_le.mpr
            intro x hx
            have hxK : x ∈ LinearMap.ker f ⊓ F (i+1) := hB' ▸ subset_span hx.1
            exact Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp hxK).1, hx.2⟩
          · exact le_trans h1.ge (span_mono (Set.inter_subset_inter_left _ hBB'))
        · apply le_antisymm
          · exact span_le.mpr Set.inter_subset_right
          · exact le_trans h2.ge (span_mono (Set.inter_subset_inter_left _ hTT'))
      · exact top_level _ _ B' T' hB' hT's
  obtain ⟨B, T, hBT, hT, hB, hTs, hj⟩ := main n
  rw [hn, inf_top_eq] at hB
  rw [hn] at hTs
  exact ⟨B, T, hBT, hT, hB, hTs, hj⟩
