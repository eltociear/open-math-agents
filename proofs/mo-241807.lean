import OMAStatements.S_mo_241807

namespace OMA.P_mo_241807

open scoped TensorProduct

/-- The coordinate index set for `n = 1`. -/
abbrev I : Type := Fin 2 × Fin 1

/-- The total cohomology for `n = 1`. -/
abbrev V : Type := I → ℂ

/-- The dimension of `V`, as it appears in the determinant line. -/
abbrev N : ℕ := Fintype.card I

/-- An enumeration of the coordinates. -/
noncomputable def ε : I ≃ Fin N := Fintype.equivFin I

/-- The standard basis of `V`, indexed by `Fin N`. -/
noncomputable def b : Module.Basis (Fin N) ℂ V := (Pi.basisFun ℂ I).reindex ε

/-- The component swap for `n = 1`. -/
abbrev τ : Equiv.Perm I := OMA.S_mo_241807.swapComponents 1

/-- The permutation of basis indices induced by the component swap. -/
noncomputable def π : Equiv.Perm (Fin N) := (ε.symm.trans τ.symm).trans ε

lemma sign_τ : Equiv.Perm.sign τ = -1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  show Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : Fin 1 => Equiv.swap (0 : Fin 2) 1) = -1
  rw [Equiv.Perm.sign_prodCongrLeft]
  simp [Equiv.Perm.sign_swap hne]

lemma sign_π : Equiv.Perm.sign π = -1 := by
  unfold π
  rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_symm, sign_τ]

lemma f_b (i : Fin N) : LinearMap.funLeft ℂ ℂ τ (b i) = b (π i) := by
  have h1 : b i = Pi.single (ε.symm i) (1 : ℂ) := by simp [b]
  have h2 : b (π i) = Pi.single (τ.symm (ε.symm i)) (1 : ℂ) := by simp [b, π]
  rw [h1, h2]
  funext x
  rw [LinearMap.funLeft_apply]
  simp only [Pi.single_apply]
  by_cases h : τ x = ε.symm i
  · rw [if_pos h, if_pos ((Equiv.eq_symm_apply τ).mpr h)]
  · rw [if_neg h, if_neg (fun h' => h ((Equiv.eq_symm_apply τ).mp h'))]

/-- The generator of the determinant line of `V`. -/
noncomputable def w : ⋀[ℂ]^N V := exteriorPower.ιMulti ℂ N b

lemma detSwap_w : OMA.S_mo_241807.detSwap 1 w = -w := by
  have hfb : (LinearMap.funLeft ℂ ℂ τ) ∘ b = b ∘ π := funext f_b
  unfold OMA.S_mo_241807.detSwap w
  rw [exteriorPower.map_apply_ιMulti, hfb, AlternatingMap.map_perm, sign_π]
  simp

lemma w_ne : w ≠ 0 := by
  intro h
  have h1 := exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b
  rw [show exteriorPower.ιMulti ℂ N b = 0 from h, map_zero, Module.Basis.det_self] at h1
  exact zero_ne_one h1

lemma tmul_comm (x y : OMA.S_mo_241807.DetLine (Fin 1)) : x ⊗ₜ[ℂ] y = y ⊗ₜ[ℂ] x := by
  have h : Module.finrank ℂ (OMA.S_mo_241807.DetLine (Fin 1)) = 1 := by
    rw [exteriorPower.finrank_eq, Module.finrank_fintype_fun_eq_card]
    simp
  obtain ⟨g, -, hg⟩ := finrank_eq_one_iff'.mp h
  obtain ⟨c, rfl⟩ := hg x
  obtain ⟨d, rfl⟩ := hg y
  rw [TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul, mul_comm]

end OMA.P_mo_241807

open scoped TensorProduct in
/-- Disproof for `n = 1`: the determinant line of `Fin 1 → ℂ` is one-dimensional so `x ⊗ y = y ⊗ x`, forcing the swap to act trivially on the determinant line of `ℂ²`, where it actually acts by `-1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241807.main) := by
  intro h
  obtain ⟨μ, hμ⟩ := h 1
  have hfix : ∀ t : OMA.S_mo_241807.DetLine (Fin 1) ⊗[ℂ] OMA.S_mo_241807.DetLine (Fin 1),
      OMA.S_mo_241807.detSwap 1 (μ t) = μ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [μ.map_zero, LinearMap.map_zero]
    | tmul x y => rw [hμ, OMA.P_mo_241807.tmul_comm y x]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have h1 := hfix (μ.symm OMA.P_mo_241807.w)
  rw [LinearEquiv.apply_symm_apply, OMA.P_mo_241807.detSwap_w] at h1
  apply OMA.P_mo_241807.w_ne
  have h2 : (2 : ℂ) • OMA.P_mo_241807.w = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  simpa using h2
