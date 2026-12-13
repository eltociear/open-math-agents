import OMAStatements.S_mo_366411
import Mathlib

/-- The function x ^ (-1/2) is locally integrable, but its square agrees with 1/x on (0, 1], which is not integrable there. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366411.main) := by
  intro h
  have hf : MeasureTheory.LocallyIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume := by
    rw [MeasureTheory.locallyIntegrable_iff]
    intro k hk
    obtain ⟨a, ha⟩ := hk.bddBelow
    obtain ⟨b, hb⟩ := hk.bddAbove
    have hkab : k ⊆ Set.Icc a (max a b) := fun x hx => ⟨ha hx, (hb hx).trans (le_max_right a b)⟩
    have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) MeasureTheory.volume a
        (max a b) := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left a b)).1 hint).mono_set hkab
  have hsq := h _ hf
  have h1 := hsq.integrableOn_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have h2 : IntervalIntegrable
      (fun x : ℝ => x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ)) MeasureTheory.volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 h1
  have h3 : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume 0 1 := by
    refine (intervalIntegrable_congr (fun x hx => ?_)).1 h2
    rw [Set.uIoc_of_le zero_le_one] at hx
    show x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) = x⁻¹
    rw [← Real.rpow_add hx.1, ← Real.rpow_neg_one]
    norm_num
  rw [intervalIntegrable_inv_iff] at h3
  rcases h3 with h4 | h4
  · norm_num at h4
  · exact h4 Set.left_mem_uIcc
