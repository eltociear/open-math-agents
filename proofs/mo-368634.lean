import OMAStatements.S_mo_368634
import Mathlib

namespace OMA.P_mo_368634
open OMA.S_mo_368634 TensorProduct Matrix

abbrev G := GL (Fin 2) ℂ
abbrev H := MonoidAlgebra ℂ G
abbrev V := Fin 2 → ℂ

noncomputable def fG : G →* Module.End ℂ V :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Module.End ℂ V).toRingEquiv.toMonoidHom).comp
    (Units.coeHom _)

noncomputable def σ : H →ₐ[ℂ] Module.End ℂ V := MonoidAlgebra.lift ℂ (Module.End ℂ V) G fG
noncomputable def ρ : H →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (Bialgebra.counitAlgHom ℂ H)
noncomputable def α : ℂ →ₐ[ℂ] Module.End ℂ V := Algebra.ofId ℂ _

theorem counit_s (g : G) (c : ℂ) : Bialgebra.counitAlgHom ℂ H (MonoidAlgebra.single g c) = c := by
  simp [MonoidAlgebra.counit_single]

theorem comul_s (g : G) (c : ℂ) : Bialgebra.comulAlgHom ℂ H (MonoidAlgebra.single g c) =
    MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g c := by
  simp [MonoidAlgebra.comul_single]

theorem rho_s (g : G) (c : ℂ) (a : ℂ) : ρ (MonoidAlgebra.single g c) a = c * a := by
  simp [ρ, Algebra.ofId_apply]

theorem sigma_s (g : G) (c : ℂ) (v : V) :
    σ (MonoidAlgebra.single g c) v = c • ((g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) := by
  simp only [σ, MonoidAlgebra.lift_single, LinearMap.smul_apply]; rfl

theorem quasi : IsQuasitriangular (H := H) 1 where
  invertible := isUnit_one
  intertwine h := by
    rw [one_mul, mul_one]
    exact (Coalgebra.comm_comul ℂ h).symm
  hexagon_left := by simp [← Algebra.TensorProduct.one_def]
  hexagon_right := by simp [← Algebra.TensorProduct.one_def]

theorem braided : BraidedCommAlgebra (H := H) (A := ℂ) 1 ρ where
  unit_equivariant h := by simp [ρ, Algebra.ofId_apply]
  mul_equivariant h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single g c =>
      rw [comul_s, tensorAct, map₂_apply_tmul]
      simp [rho_s]; ring
  braided_comm a b := by
    rw [tensorAct, Algebra.TensorProduct.one_def, map₂_apply_tmul]
    simp [mul_comm]

theorem internal : InternalModule (A := ℂ) (V := V) ρ σ α := by
  intro h a v
  induction h using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single g c =>
    rw [comul_s, tensorAct, map₂_apply_tmul]
    simp [rho_s, sigma_s, α, Algebra.ofId_apply, mul_comm]

noncomputable def mkU (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det ≠ 0) : G :=
  M.nonsingInvUnit (isUnit_iff_ne_zero.mpr h)

theorem simple : SimpleInternalModule (A := ℂ) σ α := by
  refine ⟨inferInstance, fun W hσ _ => ?_⟩
  have hM : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M.det ≠ 0), ∀ v ∈ W, M *ᵥ v ∈ W := by
    intro M h v hv
    have := hσ (MonoidAlgebra.single (mkU M h) 1) v hv
    rw [sigma_s, one_smul] at this; exact this
  have hP := hM !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  have hD1 := hM !![2, 0; 0, 1] (by simp [Matrix.det_fin_two])
  have hD2 := hM !![1, 0; 0, 2] (by simp [Matrix.det_fin_two])
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).mp hW
  have e0e1 : ∀ x : V, x = x 0 • (Pi.single 0 1 : V) + x 1 • (Pi.single 1 1 : V) := by
    intro x; funext i; fin_cases i <;> simp
  have hPe0 : !![(0 : ℂ), 1; 1, 0] *ᵥ (Pi.single 0 1 : V) = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hPe1 : !![(0 : ℂ), 1; 1, 0] *ᵥ (Pi.single 1 1 : V) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : !![(2 : ℂ), 0; 0, 1] *ᵥ v - v = v 0 • (Pi.single 0 1 : V) := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail] <;> ring
  have h2 : !![(1 : ℂ), 0; 0, 2] *ᵥ v - v = v 1 • (Pi.single 1 1 : V) := by
    funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.vecHead,
      Matrix.vecTail] <;> ring
  have hboth : (Pi.single 0 1 : V) ∈ W ∧ (Pi.single 1 1 : V) ∈ W := by
    by_cases ha : v 0 = 0
    · have hb : v 1 ≠ 0 := by
        intro hb; apply hv0; funext i; fin_cases i <;> simp [ha, hb]
      have m1 : (Pi.single 1 1 : V) ∈ W := by
        have := W.smul_mem (v 1)⁻¹ (W.sub_mem (hD2 v hv) hv)
        rwa [h2, smul_smul, inv_mul_cancel₀ hb, one_smul] at this
      exact ⟨by simpa [hPe1] using hP _ m1, m1⟩
    · have m0 : (Pi.single 0 1 : V) ∈ W := by
        have := W.smul_mem (v 0)⁻¹ (W.sub_mem (hD1 v hv) hv)
        rwa [h1, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
      exact ⟨m0, by simpa [hPe0] using hP _ m0⟩
  rw [eq_top_iff]
  intro x _
  rw [e0e1 x]
  exact W.add_mem (W.smul_mem _ hboth.1) (W.smul_mem _ hboth.2)

end OMA.P_mo_368634

open OMA.P_mo_368634 in
/-- Counterexample with the tensor unit as algebra: H = ℂ[GL₂(ℂ)] with trivial R-matrix 1,
A = ℂ acting through the counit, V = ℂ² the tautological simple module, of dimension 2. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368634.main) := by
  intro h
  have := h H 1 quasi ℂ ρ braided V σ α internal simple
  rw [Module.finrank_fin_fun] at this
  norm_num at this
