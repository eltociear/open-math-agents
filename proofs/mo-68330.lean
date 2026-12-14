import OMAStatements.S_mo_68330

/-- Disproof: the orientation action only ever multiplies by a sign, but the permutation representation of `S₂` on `ℤ[Fin 2]` sends a basis vector to the other one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68330.main) := by
  intro h
  obtain ⟨d, V, W, A, e, he⟩ := h (Equiv.Perm (Fin 2)) (MonoidAlgebra ℤ (Fin 2))
    (Representation.ofMulAction ℤ (Equiv.Perm (Fin 2)) (Fin 2))
  have h1 := he (Equiv.swap 0 1) (MonoidAlgebra.single 0 1)
  have key : (Representation.ofMulAction ℤ (Equiv.Perm (Fin 2)) (Fin 2)) (Equiv.swap 0 1)
      (MonoidAlgebra.single 0 1) = MonoidAlgebra.single 1 1 := by
    rw [Representation.ofMulAction_single]
    rfl
  rw [key] at h1
  unfold OMA.S_mo_68330.orientationAction at h1
  split_ifs at h1
  · have h2 := e.injective h1
    have h3 := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h2) 0
    simp at h3
  · rw [← map_neg] at h1
    have h2 := e.injective h1
    have h3 := DFunLike.congr_fun (congrArg MonoidAlgebra.coeff h2) 1
    simp at h3
