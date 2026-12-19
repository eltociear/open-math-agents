import OMAStatements.S_mo_184288
import Mathlib

namespace OMA.P_mo_184288

open OMA.S_mo_184288

lemma part1 {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (ε : ℝ) (hZ : IsClosed (Z : Set (H × X))) (hε : ε < 1)
    (h : ∀ z ∈ Z, ‖z.2‖ ≤ ε * ‖z‖) :
    ∃ P : (H × X) →L[ℂ] (H × X),
      (∀ w, P (P w) = P w) ∧ (∀ w, P w ∈ Z) ∧ (∀ z ∈ Z, P z = z) ∧ (∀ w, ‖P w‖ ≤ ‖w‖) := by
  have hnorm : ∀ z ∈ Z, ‖z.1‖ = ‖z‖ := by
    intro z hz
    have h1 := h z hz
    have h2 : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
    rcases le_total ‖z.1‖ ‖z.2‖ with h3 | h3
    · rw [max_eq_right h3] at h2
      rw [h2] at h1
      have h5 := norm_nonneg z.2
      have h4 : ‖z.2‖ = 0 := by nlinarith
      rw [h2, h4]
      rw [h4] at h3
      exact le_antisymm h3 (norm_nonneg _)
    · rw [h2, max_eq_left h3]
  have : CompleteSpace Z := hZ.completeSpace_coe
  let φ : Z →ₗᵢ[ℂ] H :=
    { toLinearMap := (LinearMap.fst ℂ H X).comp Z.subtype
      norm_map' := fun z => hnorm z.1 z.2 }
  let M : Submodule ℂ H := LinearMap.range φ.toLinearMap
  have hMc : IsComplete (M : Set H) := φ.isometry.isUniformInducing.isComplete_range
  have : CompleteSpace M := hMc.completeSpace_coe
  let Ψ : Z ≃ₗᵢ[ℂ] M := φ.equivRange
  let P : (H × X) →L[ℂ] (H × X) := Z.subtypeL.comp
    ((Ψ.symm.toContinuousLinearEquiv : M →L[ℂ] Z).comp
      (M.orthogonalProjectionOnto.comp (ContinuousLinearMap.fst ℂ H X)))
  have hin : ∀ w, P w ∈ Z := fun w => (Ψ.symm (M.orthogonalProjectionOnto w.1)).2
  have hfix : ∀ z ∈ Z, P z = z := by
    intro z hz
    have hm : M.orthogonalProjectionOnto z.1 = Ψ ⟨z, hz⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (Ψ ⟨z, hz⟩)
    show ((Ψ.symm (M.orthogonalProjectionOnto z.1) : Z) : H × X) = z
    rw [hm, Ψ.symm_apply_apply]
  refine ⟨P, fun w => hfix _ (hin w), hin, hfix, fun w => ?_⟩
  have e1 : ‖P w‖ = ‖M.orthogonalProjectionOnto w.1‖ := Ψ.symm.norm_map _
  have e2 : ‖M.orthogonalProjectionOnto w.1‖ ≤ ‖w.1‖ :=
    (M.orthogonalProjectionOnto.le_opNorm w.1).trans
      (mul_le_of_le_one_left (norm_nonneg _) M.orthogonalProjectionOnto_norm_le)
  have e3 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  rw [e1]
  exact e2.trans e3

lemma part2a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Submodule ℂ E)
    (hF : FiniteDimensional ℂ F) : OMA.S_mo_184288.IsComplemented F := by
  have := hF
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional F
  refine ⟨F.subtypeL.comp f, fun x => ?_, fun x => (f x).2, fun z hz => ?_⟩
  · show ((f (f x : E) : F) : E) = f x
    rw [hf (f x)]
  · exact congrArg Subtype.val (hf ⟨z, hz⟩)

lemma part2b {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Z₁ Z₂ : Submodule ℂ E)
    (h1 : OMA.S_mo_184288.IsComplemented Z₁) (h2 : FiniteDimensional ℂ Z₂) : OMA.S_mo_184288.IsComplemented (Z₁ ⊔ Z₂) := by
  obtain ⟨P, -, hPZ, hPz⟩ := h1
  let Q : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - P
  have hQ : ∀ x, Q x = x - P x := fun x => rfl
  have := h2
  have hW : FiniteDimensional ℂ (Z₂.map Q.toLinearMap) := inferInstance
  obtain ⟨R, -, hRW, hRw⟩ := part2a (Z₂.map Q.toLinearMap) hW
  have hin : ∀ x, (P + R.comp Q) x ∈ Z₁ ⊔ Z₂ := by
    intro x
    obtain ⟨b, hb, hbe⟩ := hRW (Q x)
    have hbe' : b - P b = R (Q x) := hbe
    show P x + R (Q x) ∈ _
    rw [← hbe']
    have e : P x + (b - P b) = (P x - P b) + b := by abel
    rw [e]
    exact Submodule.add_mem_sup (Z₁.sub_mem (hPZ x) (hPZ b)) hb
  have hfix : ∀ z ∈ Z₁ ⊔ Z₂, (P + R.comp Q) z = z := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have hQa : Q a = 0 := by rw [hQ, hPz a ha, sub_self]
    have hQb : R (Q b) = Q b := hRw _ (Submodule.mem_map_of_mem hb)
    show P (a + b) + R (Q (a + b)) = a + b
    rw [map_add Q, hQa, zero_add, hQb, map_add, hPz a ha, hQ]
    abel
  exact ⟨P + R.comp Q, fun x => hfix _ (hin x), hin, hfix⟩

lemma part3 {H₀ X : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (T : H₀ →L[ℂ] X) (ε : ℝ)
    (hT : IsFiniteRankApprox T) (hε : 0 < ε) :
    ∃ K₁ K₂ : Submodule ℂ H₀,
      IsClosed (K₁ : Set H₀) ∧ FiniteDimensional ℂ K₂ ∧ K₁ ⊔ K₂ = ⊤ ∧
      ∀ u ∈ K₁, ‖T u‖ ≤ ε * ‖u‖ := by
  obtain ⟨F, hF, hTF⟩ := hT ε hε
  have hK : IsClosed ((LinearMap.ker F.toLinearMap : Submodule ℂ H₀) : Set H₀) := F.isClosed_ker
  have : CompleteSpace (LinearMap.ker F.toLinearMap) := hK.completeSpace_coe
  refine ⟨LinearMap.ker F.toLinearMap, (LinearMap.ker F.toLinearMap)ᗮ, hK, ?_,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection, ?_⟩
  · have := hF
    let g : (LinearMap.ker F.toLinearMap)ᗮ →ₗ[ℂ] LinearMap.range F.toLinearMap :=
      F.toLinearMap.rangeRestrict.comp (LinearMap.ker F.toLinearMap)ᗮ.subtype
    have hg : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h0 : F (u : H₀) = 0 := congrArg Subtype.val hu
      have hk : (u : H₀) ∈ LinearMap.ker F.toLinearMap := h0
      have h1 : inner ℂ (u : H₀) (u : H₀) = 0 := (Submodule.mem_orthogonal _ _).1 u.2 _ hk
      exact Subtype.ext (inner_self_eq_zero.1 h1)
    exact FiniteDimensional.of_injective g hg
  · intro u hu
    have h0 : F u = 0 := hu
    have h1 := hTF u
    rw [h0, sub_zero] at h1
    exact h1

lemma part4 {H H₀ X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (Z : Submodule ℂ (H × X)) (e : H₀ ≃L[ℂ] Z) (hZ : IsClosed (Z : Set (H × X)))
    (hT : IsFiniteRankApprox
      ((ContinuousLinearMap.snd ℂ H X).comp (Z.subtypeL.comp e.toContinuousLinearMap))) :
    OMA.S_mo_184288.IsComplemented Z := by
  have hC : 0 < ‖(e.symm : Z →L[ℂ] H₀)‖ + 1 := by positivity
  generalize hCdef : ‖(e.symm : Z →L[ℂ] H₀)‖ + 1 = C at hC
  have hCb : ∀ u : H₀, ‖u‖ ≤ C * ‖(e u : H × X)‖ := by
    intro u
    have h1 := (e.symm : Z →L[ℂ] H₀).le_opNorm (e u)
    rw [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] at h1
    have h3 : ‖e u‖ = ‖(e u : H × X)‖ := rfl
    rw [h3] at h1
    have h2 : (0 : ℝ) ≤ ‖(e u : H × X)‖ := norm_nonneg _
    rw [← hCdef]
    nlinarith
  obtain ⟨K₁, K₂, hK1, hK2, hsup, hsm⟩ := part3 _ (1 / (2 * C)) hT (by positivity)
  let L : H₀ →ₗ[ℂ] H × X := Z.subtype.comp e.toLinearEquiv.toLinearMap
  have hLr : LinearMap.range L = Z := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hcl : IsClosed ((K₁.map L : Submodule ℂ (H × X)) : Set (H × X)) := by
    rw [Submodule.map_coe]
    have he : Topology.IsClosedEmbedding (fun u : H₀ => ((e u : Z) : H × X)) :=
      hZ.isClosedEmbedding_subtypeVal.comp e.toHomeomorph.isClosedEmbedding
    exact he.isClosedMap _ hK1
  have hsmall : ∀ z ∈ K₁.map L, ‖z.2‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    rintro z ⟨u, hu, rfl⟩
    have h1 : ‖(L u).2‖ ≤ 1 / (2 * C) * ‖u‖ := hsm u hu
    have h2 : ‖u‖ ≤ C * ‖L u‖ := hCb u
    calc ‖(L u).2‖ ≤ 1 / (2 * C) * ‖u‖ := h1
      _ ≤ 1 / (2 * C) * (C * ‖L u‖) := by gcongr
      _ = 1 / 2 * ‖L u‖ := by field_simp
  obtain ⟨P, hPP, hPZ, hPz, -⟩ := part1 (K₁.map L) (1 / 2) hcl (by norm_num) hsmall
  have hfd : FiniteDimensional ℂ (K₂.map L) := inferInstance
  have key := part2b (K₁.map L) (K₂.map L) ⟨P, hPP, hPZ, hPz⟩ hfd
  rw [← Submodule.map_sup, hsup, Submodule.map_top, hLr] at key
  exact key

end OMA.P_mo_184288

/-- Small second components make the first projection an isometry on the subspace, so the
orthogonal projection onto its image gives a norm-one projection; finite-dimensional pieces are
complemented by Hahn-Banach and absorbed; the kernel of a finite-rank approximant and its
orthogonal complement split the Hilbert space. -/
theorem OMA.solution : type_of% @OMA.S_mo_184288.main :=
  ⟨OMA.P_mo_184288.part1, OMA.P_mo_184288.part2a, OMA.P_mo_184288.part2b,
    OMA.P_mo_184288.part3, OMA.P_mo_184288.part4⟩
