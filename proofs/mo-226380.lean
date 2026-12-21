import OMAStatements.S_mo_226380

namespace OMA.P_mo_226380
open OMA.S_mo_226380

noncomputable def aug (X : Type) (p : ℕ) : (X →₀ ZMod p) →ₗ[ZMod p] ZMod p :=
  Finsupp.linearCombination (ZMod p) (fun _ => 1)

lemma aug_boundary (X : Type) [TopologicalSpace X] (p : ℕ) (γ : Chains X p) :
    aug X p (boundary X p γ) = 0 := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r =>
    simp [boundary, aug, Finsupp.linearCombination_single]

end OMA.P_mo_226380

open OMA.S_mo_226380 OMA.P_mo_226380 in
/-- Faces have zero boundary; augmentation kills boundaries and paths from a base point realize zero-sum cycles; the torsor statement is subtraction of chains. -/
theorem OMA.solution : type_of% @OMA.S_mo_226380.main := by
  intro X _ _ p ι _ dim point
  refine ⟨?_, ?_, ?_⟩
  · rw [boundaries, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, faces, map_add, map_sub, boundary,
      Finsupp.linearCombination_single, one_smul]
    have h1 : edge12 1 = edge02 1 := rfl
    have h2 : edge12 0 = edge01 1 := rfl
    have h3 : edge02 0 = edge01 0 := rfl
    simp only [ContinuousMap.comp_apply, h1, h2, h3]
    abel
  · constructor
    · rintro ⟨c, γ, -, hγ⟩
      have := aug_boundary X p γ
      rw [hγ] at this
      simpa [eulerCycle, aug, Finsupp.linearCombination_single] using this
    · intro hs
      obtain ⟨x0⟩ := (inferInstance : Nonempty X)
      let path : ι → C(unitInterval, X) := fun i =>
        (PathConnectedSpace.somePath x0 (point i)).toContinuousMap
      refine ⟨(boundaries X p).mkQ (∑ i, (-1 : ZMod p) ^ dim i • Finsupp.single (path i) 1),
        _, rfl, ?_⟩
      simp only [map_sum, map_smul, boundary, Finsupp.linearCombination_single, one_smul]
      have hp0 : ∀ i, path i 0 = x0 := fun i => (PathConnectedSpace.somePath x0 (point i)).source
      have hp1 : ∀ i, path i 1 = point i := fun i =>
        (PathConnectedSpace.somePath x0 (point i)).target
      simp only [hp0, hp1, smul_sub, Finset.sum_sub_distrib, eulerCycle]
      rw [← Finset.sum_smul, hs, zero_smul, sub_zero]
  · rintro c ⟨γc, hc, hγc⟩ d
    constructor
    · rintro ⟨γd, hd, hγd⟩
      refine ⟨d - c, ⟨⟨γd - γc, by rw [map_sub, hc, hd], by simp [hγc, hγd]⟩, sub_add_cancel d c⟩, ?_⟩
      rintro y ⟨-, hy⟩
      rw [← hy, add_sub_cancel_right]
    · rintro ⟨h, ⟨⟨γh, hh, hγh⟩, rfl⟩, -⟩
      exact ⟨γh + γc, by rw [map_add, hh, hc], by simp [hγh, hγc]⟩
