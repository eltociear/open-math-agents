import OMAStatements.S_mo_343318
import Mathlib

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicTopology OMA.S_mo_343318 in
/-- Counterexample X = A = point, k = 0: the relative complex is the cokernel of an isomorphism, so H₁(X, A) = 0, while the fiber is nonempty, so its H₀ is a nonempty coproduct of copies of ℤ, hence nonzero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343318.main.{u}) := by
  intro h
  obtain ⟨e⟩ := h PUnit.{u+1} Set.univ ⟨PUnit.unit, trivial⟩ 0
  have hL : IsZero (relativeHomology PUnit.{u+1} (Set.univ : Set PUnit.{u+1}) (0 + 1)) := by
    unfold relativeHomology
    have hiso : IsIso (TopCat.ofHom (X := TopCat.of (Set.univ : Set PUnit.{u+1}))
        (Y := TopCat.of PUnit.{u+1}) ⟨Subtype.val, continuous_subtype_val⟩) := by
      refine ⟨⟨TopCat.ofHom ⟨fun _ => ⟨PUnit.unit, trivial⟩, continuous_const⟩, ?_, ?_⟩⟩ <;>
        (ext x <;> exact Subsingleton.elim _ _)
    have hz := isZero_cokernel_of_epi (integerChains.map (TopCat.ofHom (X := TopCat.of (Set.univ : Set PUnit.{u+1}))
        (Y := TopCat.of PUnit.{u+1}) ⟨Subtype.val, continuous_subtype_val⟩))
    exact (HomologicalComplex.homologyFunctor _ _ (0 + 1)).map_isZero hz
  let p0 : InclusionFiber (Set.univ : Set PUnit.{u+1}) ⟨PUnit.unit, trivial⟩ :=
    ⟨(⟨PUnit.unit, trivial⟩, ⟨(ContinuousMap.const _ PUnit.unit, ⟨1, by norm_num⟩),
      fun _ _ => rfl⟩), rfl, rfl⟩
  have hR := (hL.of_iso e.symm).of_iso
    (TopCat.singularHomology₀Iso (TopCat.of (InclusionFiber (Set.univ : Set PUnit.{u+1}) ⟨PUnit.unit, trivial⟩))
      integerCoefficients).symm
  have h1 : (𝟙 integerCoefficients) = 0 := by
    have := Sigma.ι_desc (fun _ : ZerothHomotopy (InclusionFiber (Set.univ : Set PUnit.{u+1})
      ⟨PUnit.unit, trivial⟩) => 𝟙 integerCoefficients) (ZerothHomotopy.mk p0)
    rw [← this, hR.eq_of_src (Sigma.desc _) 0, comp_zero]
  have hZ : IsZero integerCoefficients := (IsZero.iff_id_eq_zero _).mpr h1
  have hs := AddCommGrpCat.subsingleton_of_isZero hZ
  have := hs.elim (ULift.up (0 : ℤ)) (ULift.up 1)
  simp at this
