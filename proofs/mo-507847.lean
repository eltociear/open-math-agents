import OMAStatements.S_mo_507847

open scoped TensorProduct

/-- Matrices act by their linear maps; and sections are coordinates in a local basis, which exists
on a basic open of `R` because `s · conj s` is the image of `(fst s)^2`. -/
theorem OMA.solution : type_of% @OMA.S_mo_507847.main := by
  intro R _ _
  refine ⟨?_, ?_⟩
  · intro m n
    constructor
    · intro g g' h
      apply Subtype.ext
      have h1 := congrArg (fun x => x.val.toLinearMap) h
      simp only [OMA.S_mo_507847.matrixToBundleArrow] at h1
      apply Matrix.GeneralLinearGroup.toLin.injective
      apply Units.ext
      exact LinearMap.ext fun v => LinearMap.congr_fun h1 v
    · rintro ⟨e, he⟩
      let M := LinearMap.toMatrix' e.toLinearMap
      let M' := LinearMap.toMatrix' e.symm.toLinearMap
      have h1 : M * M' = 1 := by
        simp only [M, M', ← LinearMap.toMatrix'_comp]
        simp
      have h2 : M' * M = 1 := by
        simp only [M, M', ← LinearMap.toMatrix'_comp]
        simp
      let g : Matrix.GeneralLinearGroup (Fin 2) (DualNumber R) := ⟨M, M', h1, h2⟩
      have hv : ∀ v, (Matrix.mulVec M v) = e v := fun v => by
        simp [M]
      refine ⟨⟨g, Matrix.ext fun i j => ?_⟩, ?_⟩
      · have := congrFun (he j) i
        rw [← hv] at this
        simpa [g, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col] using this
      · apply Subtype.ext
        apply LinearEquiv.ext
        intro v
        change (Matrix.GeneralLinearGroup.toLin g : (Fin 2 → DualNumber R) →ₗ[DualNumber R] _) v = e v
        rw [Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply]
        exact hv v
  · intro E _ _ hE sections p
    let fst : DualNumber R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
    obtain ⟨s, hs, ⟨φ⟩⟩ := hE (PrimeSpectrum.comap fst p)
    refine ⟨s.fst, ?_, ?_⟩
    · simpa [fst] using hs
    · let S := Localization.Away (algebraMap R (DualNumber R) s.fst)
      show ∃ (m : OMA.S_mo_507847.Mat₂ S) (e : (Fin 2 → S) ≃ₗ[S] (S ⊗[DualNumber R] E)), _
      have hu : IsUnit (algebraMap (DualNumber R) S s) := by
        have h0 : s * (TrivSqZeroExt.inl s.fst - TrivSqZeroExt.inr s.snd) =
            algebraMap R (DualNumber R) s.fst * algebraMap R (DualNumber R) s.fst := by
          ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl] <;> ring
        have : IsUnit (algebraMap (DualNumber R) S
            (algebraMap R (DualNumber R) s.fst * algebraMap R (DualNumber R) s.fst)) := by
          rw [map_mul]
          exact (IsLocalization.Away.algebraMap_isUnit (S := S) (algebraMap R (DualNumber R) s.fst)).mul
            (IsLocalization.Away.algebraMap_isUnit (S := S) (algebraMap R (DualNumber R) s.fst))
        rw [← h0, map_mul] at this
        exact isUnit_of_mul_isUnit_left this
      letI alg : Algebra (Localization.Away s) S :=
        (IsLocalization.Away.lift (S := Localization.Away s) s (P := S) (g := algebraMap (DualNumber R) S) hu).toAlgebra
      haveI : IsScalarTower (DualNumber R) (Localization.Away s) S :=
        IsScalarTower.of_algebraMap_eq' (R := DualNumber R) (S := Localization.Away s) (A := S)
          (IsLocalization.Away.lift_comp (S := Localization.Away s) s (P := S) (g := algebraMap (DualNumber R) S) hu).symm
      let e1 : S ⊗[DualNumber R] E ≃ₗ[S] (Fin 2 → S) :=
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (DualNumber R)
            (Localization.Away s) S S E).symm ≪≫ₗ
          (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) φ) ≪≫ₗ
          TensorProduct.piScalarRight (Localization.Away s) S S (Fin 2)
      refine ⟨Matrix.of fun i j => e1 ((1 : S) ⊗ₜ sections j) i, e1.symm, ?_⟩
      intro j
      rw [LinearEquiv.symm_apply_eq]
      rfl
