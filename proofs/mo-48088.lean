import OMAStatements.S_mo_48088
import Mathlib

open MeasureTheory in
/-- Take ν to be the pushforward of μ under the diagonal; it is invariant because the diagonal intertwines T and T × T, and it differs from μ × μ on S × Sᶜ. -/
theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  intro X _ T μ _ hT hμ ⟨S, hS, hpos, hlt⟩
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨Measure.map (fun x => (x, x)) μ, Measure.isProbabilityMeasure_map hd.aemeasurable,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map (hT.prodMap hT) hd]
    have h1 : (Prod.map T T) ∘ (fun x : X => (x, x)) = (fun x : X => (x, x)) ∘ T := rfl
    rw [h1, ← Measure.map_map hd hT, hμ]
  · rw [← Measure.map_prod_map μ μ hT hT, hμ]
  · intro h
    have h1 : Measure.map (fun x => (x, x)) μ (S ×ˢ Sᶜ) = (μ.prod μ) (S ×ˢ Sᶜ) := by rw [h]
    rw [Measure.map_apply hd (hS.prod hS.compl), Measure.prod_prod] at h1
    have h2 : (fun x : X => (x, x)) ⁻¹' (S ×ˢ Sᶜ) = ∅ := by ext x; simp
    rw [h2, measure_empty] at h1
    have hc : μ Sᶜ ≠ 0 := by
      rw [prob_compl_eq_one_sub hS]; exact (tsub_pos_of_lt hlt).ne'
    exact mul_ne_zero hpos.ne' hc h1.symm
