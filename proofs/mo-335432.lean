import OMAStatements.S_mo_335432
import Mathlib

open OMA.S_mo_335432 in
/-- Direct computation for the flow identities; the measure clause forces μ(univ) = e^{-t} μ(univ) with 0 < μ(univ) < ∞, impossible. -/
theorem OMA.solution : type_of% @OMA.S_mo_335432.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t a b p
    simp only [affineMonodromy, verticalFlow]
    ext
    · simp
    · simp only; ring
  · intro t p hp
    simp only [hypAreaDensity, verticalFlow]
    rw [Real.exp_neg, zpow_neg, zpow_neg]
    have := Real.exp_pos t
    field_simp
  · intro X _ μ E t hpos hfin hE ht ⟨φ, h1, h2⟩
    rw [h1] at h2
    have hEc : μ Eᶜ = μ Set.univ := by
      apply le_antisymm (MeasureTheory.measure_mono (Set.subset_univ _))
      calc μ Set.univ ≤ μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
        _ ≤ μ E + μ Eᶜ := MeasureTheory.measure_union_le _ _
        _ = μ Eᶜ := by rw [hE, zero_add]
    rw [hEc] at h2
    have hlt : ENNReal.ofReal (Real.exp (-t)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by rw [Real.exp_lt_one_iff]; linarith)
    have h3 : ENNReal.ofReal (Real.exp (-t)) * μ Set.univ < 1 * μ Set.univ :=
      ENNReal.mul_lt_mul_left hpos.ne' hfin.ne hlt
    rw [one_mul] at h3
    exact h3.ne' h2
