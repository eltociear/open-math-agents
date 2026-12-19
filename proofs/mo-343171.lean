import OMAStatements.S_mo_343171
open OMA.S_mo_343171
/-- Part 1 by additivity relations in K; part 2 by lifting μ from the free group through the quotient. -/
theorem OMA.solution : type_of% @OMA.S_mo_343171.main := by
  intro S
  refine ⟨?_, ?_⟩
  · intro X Y Z U V hY hZ hUV
    have h1 : cls X = cls Y + cls U := by
      have : (FreeAbelianGroup.of X - FreeAbelianGroup.of Y - FreeAbelianGroup.of U :
          FreeAbelianGroup (OMA.S_mo_343171.Variety S)) ∈ OMA.S_mo_343171.relations S :=
        AddSubgroup.subset_closure (Or.inr ⟨X, Y, U, hY, rfl⟩)
      have h := (QuotientAddGroup.eq_zero_iff _).mpr this
      simp only [QuotientAddGroup.mk_sub] at h
      unfold OMA.S_mo_343171.cls
      simp only [QuotientAddGroup.mk'_apply]
      rw [← sub_eq_zero, ← h]; abel
    have h2 : cls X = cls Z + cls V := by
      have : (FreeAbelianGroup.of X - FreeAbelianGroup.of Z - FreeAbelianGroup.of V :
          FreeAbelianGroup (OMA.S_mo_343171.Variety S)) ∈ OMA.S_mo_343171.relations S :=
        AddSubgroup.subset_closure (Or.inr ⟨X, Z, V, hZ, rfl⟩)
      have h := (QuotientAddGroup.eq_zero_iff _).mpr this
      simp only [QuotientAddGroup.mk_sub] at h
      unfold OMA.S_mo_343171.cls
      simp only [QuotientAddGroup.mk'_apply]
      rw [← sub_eq_zero, ← h]; abel
    have h3 : cls U = cls V := by
      have : (FreeAbelianGroup.of U - FreeAbelianGroup.of V :
          FreeAbelianGroup (OMA.S_mo_343171.Variety S)) ∈ OMA.S_mo_343171.relations S :=
        AddSubgroup.subset_closure (Or.inl ⟨U, V, hUV, rfl⟩)
      have h := (QuotientAddGroup.eq_zero_iff _).mpr this
      simp only [QuotientAddGroup.mk_sub] at h
      unfold OMA.S_mo_343171.cls
      simp only [QuotientAddGroup.mk'_apply]
      exact sub_eq_zero.mp h
    have := h1.symm.trans h2
    rw [h3] at this
    exact add_right_cancel this
  · intro A _ μ hS hC
    let g : FreeAbelianGroup (OMA.S_mo_343171.Variety S) →+ A := FreeAbelianGroup.lift μ
    have hle : OMA.S_mo_343171.relations S ≤ g.ker := by
      unfold OMA.S_mo_343171.relations
      rw [AddSubgroup.closure_le]
      rintro r (⟨X, Y, h, rfl⟩ | ⟨X, Y, U, h, rfl⟩)
      · simp [g, AddMonoidHom.mem_ker, hS X Y h]
      · simp [g, AddMonoidHom.mem_ker, hC X Y U h]
    refine ⟨QuotientAddGroup.lift _ g hle, fun X => ?_⟩
    simp [OMA.S_mo_343171.cls, g]
