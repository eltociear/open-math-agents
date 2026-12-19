import OMAStatements.S_mo_283629
import Mathlib.Analysis.LocallyConvex.SeparatingDual

namespace OMA.P_mo_283629
open OMA.S_mo_283629 Filter Topology
open scoped ContDiff

variable {M E V : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : M → Type}

lemma readIn_ev (ei ej : OpenPartialHomeomorph M E) (ai aj : ∀ x, F x ≃ V) (s : ∀ x, F x)
    (x : M) (hi : x ∈ ei.source) (hj : x ∈ ej.source) :
    modelChange ei ej ai aj (readIn ej aj s) =ᶠ[𝓝 (ei x)] readIn ei ai s := by
  have h2 : ei.symm ⁻¹' ej.source ∈ 𝓝 (ei x) :=
    (ei.continuousAt_symm (ei.map_source hi)).preimage_mem_nhds
      (ej.open_source.mem_nhds (by rw [ei.left_inv hi]; exact hj))
  filter_upwards [h2] with u hu
  have hy : ej.symm (ej (ei.symm u)) = ei.symm u := ej.left_inv hu
  have key : (fun z => aj z (s z)) (ej.symm (ej (ei.symm u))) =
      (fun z => aj z (s z)) (ei.symm u) := by rw [hy]
  simp only at key
  simp only [modelChange, readIn]
  rw [key, Equiv.symm_apply_apply]

lemma readIn_writeIn (ej : OpenPartialHomeomorph M E) (aj : ∀ x, F x ≃ V) (f : E → V)
    (x : M) (hj : x ∈ ej.source) :
    readIn ej aj (writeIn ej aj f) =ᶠ[𝓝 (ej x)] f := by
  filter_upwards [ej.open_target.mem_nhds (ej.map_source hj)] with u hu
  simp only [readIn, writeIn, Equiv.apply_symm_apply, ej.right_inv hu]

end OMA.P_mo_283629

theorem OMA.solution : type_of% @OMA.S_mo_283629.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M E V W ι _ _ _ _ _ F H e a b L hcov hsm hloc
    constructor
    · rintro ⟨D, hD⟩ i j x hi hj f hf
      have hev := OMA.P_mo_283629.readIn_writeIn (e j) (a j) f x hj
      have hsj := hf.congr_of_eventuallyEq hev
      have h1 := hD (OMA.S_mo_283629.writeIn (e j) (a j) f) j x hj hsj
      rw [hloc _ _ _ hev] at h1
      have h2 := hD (OMA.S_mo_283629.writeIn (e j) (a j) f) i x hi (hsm i j x hi hj f hf)
      change b i x (D _ x) = L (OMA.S_mo_283629.modelChange (e i) (e j) (a i) (a j) f) (e i x) at h2
      rw [← h2, ← h1, Equiv.symm_apply_apply]
    · intro hcov'
      choose c hc using hcov
      refine ⟨fun s x => (b (c x) x).symm
        (L (OMA.S_mo_283629.readIn (e (c x)) (a (c x)) s) (e (c x) x)), ?_⟩
      intro s i x hi hs
      have hev := OMA.P_mo_283629.readIn_ev (e (c x)) (e i) (a (c x)) (a i) s x (hc x) hi
      have hsm0 := (hsm (c x) i x (hc x) hi _ hs).congr_of_eventuallyEq hev.symm
      have := hcov' i (c x) x hi (hc x) _ hsm0
      rw [hloc _ _ _ (OMA.P_mo_283629.readIn_ev (e i) (e (c x)) (a i) (a (c x)) s x hi (hc x))]
        at this
      exact this.symm
  · intro E _ _ φ x v w hφ
    constructor
    · intro h
      rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
      intro g
      have := h g g.contDiff.contDiffAt
      rw [fderiv_comp x g.differentiableAt hφ, ContinuousLinearMap.fderiv] at this
      simpa using this
    · intro h f hf
      rw [fderiv_comp x (hf.differentiableAt (by simp)) hφ, ContinuousLinearMap.comp_apply, h]
  · intro E _ _ v h
    rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]
    intro g
    have := h g g.contDiff.contDiffAt
    have hc : (⇑g ∘ Neg.neg : E → ℝ) = ⇑(-g) := by funext y; simp
    rw [hc, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at this
    simp at this
    linarith
