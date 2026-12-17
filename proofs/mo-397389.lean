import OMAStatements.S_mo_397389
/-- Every vector in the range of the differential has coordinate sum zero, so `Pi.single 0 1` is not in it and the quotient is nontrivial. -/
theorem OMA.solution : type_of% @OMA.S_mo_397389.main := by
  intro m
  rw [Submodule.Quotient.nontrivial_iff]
  intro h
  have key : ∀ v ∈ LinearMap.range (OMA.S_mo_397389.topDifferential m), ∑ i, v i = 0 := by
    rintro _ ⟨a, rfl⟩
    simp only [OMA.S_mo_397389.topDifferential, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro p _
    simp [Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hm : (Pi.single 0 1 : Fin (m + 1) → ℤ) ∈
      LinearMap.range (OMA.S_mo_397389.topDifferential m) := h ▸ Submodule.mem_top
  have := key _ hm
  simp at this
