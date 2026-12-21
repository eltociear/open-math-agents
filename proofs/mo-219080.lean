import OMAStatements.S_mo_219080
import Mathlib.Topology.Connected.LocallyPathConnected

/-- Take balls `A ⊆ D ⊆ B ⊆ U` with `H D ≃ Bool`; let `O` be `A` together with the path components of
`B \ M` that meet `A \ M`. These are open, and factoring through `H D` shows there are at most two. -/
theorem OMA.solution : type_of% @OMA.S_mo_219080.main := by
  intro E _ _ M p ball H ext pair hM hp hbase hD hfun hcompat hpair U hU hpU
  obtain ⟨B, hBb, hBo, hpB, hBU⟩ := hbase U hU hpU
  obtain ⟨D, hDo, hpD, hDB, ⟨e⟩⟩ := hD B hBo hpB
  obtain ⟨A, hAb, hAo, hpA, hAD⟩ := hbase D hDo hpD
  have hAB : A ⊆ B := hAD.trans hDB
  have hBM : IsOpen (B \ M) := hBo.sdiff hM
  by_cases hne : ∃ a, a ∈ A \ M
  · obtain ⟨a, ha⟩ := hne
    have inB : ∀ w ∈ A \ M, w ∈ B \ M := fun w hw => ⟨hAB hw.1, hw.2⟩
    obtain ⟨O, hO⟩ : ∃ O : Set E, O = A ∪ ⋃ y ∈ A \ M, pathComponentIn (B \ M) y := ⟨_, rfl⟩
    have memO : ∀ c, (∃ y ∈ A \ M, JoinedIn (B \ M) y c) → c ∈ O := by
      rintro c ⟨y, hy, hc⟩
      rw [hO]
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨y, hy, hc⟩
    have key : ∀ x ∈ O \ M, ∃ y ∈ A \ M, JoinedIn (B \ M) y x := by
      rintro x ⟨hx, hxM⟩
      rw [hO] at hx
      rcases hx with hx | hx
      · exact ⟨x, ⟨hx, hxM⟩, JoinedIn.refl ⟨hAB hx, hxM⟩⟩
      · simp only [Set.mem_iUnion] at hx
        obtain ⟨y, hy, hc⟩ := hx
        exact ⟨y, hy, hc⟩
    have lift : ∀ x y x', x' ∈ A \ M → JoinedIn (B \ M) x' x → JoinedIn (B \ M) x y →
        JoinedIn (O \ M) x y := by
      intro x y x' hx' hj h
      obtain ⟨γ, hγ⟩ := h
      refine ⟨γ, fun t => ⟨memO _ ⟨x', hx', hj.trans ?_⟩, (hγ t).2⟩⟩
      have h0 : x = γ.extend (min 0 (t : ℝ)) := by rw [min_eq_left t.2.1, γ.extend_zero]
      refine ⟨(γ.truncate 0 t).cast h0 (γ.extend_extends' t).symm, fun s => ?_⟩
      have hs : (γ.truncate 0 (t : ℝ)) s ∈ Set.range γ := γ.truncate_range ⟨s, rfl⟩
      obtain ⟨u, hu⟩ := hs
      rw [Path.cast_coe, ← hu]
      exact hγ u
    have cls : ∀ w ∈ A \ M, pair B a w = ext hDB (ext hAD (pair A a w)) := by
      intro w hw
      rw [← hfun hAD hDB, hcompat hAb hBb _ a w ha hw]
    have fin : ∀ x y x' y', x' ∈ A \ M → y' ∈ A \ M → JoinedIn (B \ M) x' x →
        JoinedIn (B \ M) y' y → e (ext hAD (pair A a x')) = e (ext hAD (pair A a y')) →
        JoinedIn (O \ M) x y := by
      intro x y x' y' hx' hy' jx jy h
      have h1 : pair B a x' = pair B a y' := by
        rw [cls x' hx', cls y' hy', e.injective h]
      have j : JoinedIn (B \ M) x' y' :=
        (hpair B hBb a x' y' (inB a ha) (inB x' hx') (inB y' hy')).1 h1
      exact lift x y x' hx' jx (jx.symm.trans (j.trans jy))
    have pig : ∀ u v w : Bool, u = v ∨ u = w ∨ v = w := by decide
    refine ⟨O, ?_, ?_, ?_, ?_⟩
    · rw [hO]
      exact hAo.union (isOpen_biUnion fun y _ => hBM.pathComponentIn y)
    · rw [hO]
      exact Or.inl hpA
    · rw [hO]
      refine Set.union_subset (hAB.trans hBU) ?_
      intro c hc
      simp only [Set.mem_iUnion] at hc
      obtain ⟨y, hy, hc⟩ := hc
      exact hBU hc.target_mem.1
    · intro x hx y hy z hz
      obtain ⟨x', hx', jx⟩ := key x hx
      obtain ⟨y', hy', jy⟩ := key y hy
      obtain ⟨z', hz', jz⟩ := key z hz
      rcases pig (e (ext hAD (pair A a x'))) (e (ext hAD (pair A a y')))
        (e (ext hAD (pair A a z'))) with h | h | h
      · exact Or.inl (fin x y x' y' hx' hy' jx jy h)
      · exact Or.inr (Or.inl (fin x z x' z' hx' hz' jx jz h))
      · exact Or.inr (Or.inr (fin y z y' z' hy' hz' jy jz h))
  · exact ⟨A, hAo, hpA, hAB.trans hBU, fun x hx => (hne ⟨x, hx⟩).elim⟩
