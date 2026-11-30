import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

-- Credit: @eltociear
-- Substitute t = x^ε, so x^3 = t^(3/ε). Mathlib's tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero gives t^(3/ε)·exp(-c t) ≤ 1 for t ≥ T, and it is at most max(T,0)^(3/ε) below T; with (x+1)^3 ≤ 8(x^3+1) and exp(-c t) ≤ 1 this bounds the product.

namespace EltQ_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

theorem key : ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x →
    Real.exp (-c * x ^ ε) * (x + 1) ^ 3 ≤ M := by
  intro c ε hc hε
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / ε) c hc
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (ht.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨8 * (max 1 ((max T 0) ^ (3 / ε)) + 1), by positivity, fun x hx => ?_⟩
  have ht0 : 0 ≤ x ^ ε := Real.rpow_nonneg hx ε
  have hx3 : x ^ 3 = (x ^ ε) ^ (3 / ε) := by
    rw [← Real.rpow_mul hx, mul_div_cancel₀ (3 : ℝ) hε.ne']
    norm_num
  have hB : (x ^ ε) ^ (3 / ε) * Real.exp (-c * x ^ ε) ≤ max 1 ((max T 0) ^ (3 / ε)) := by
    rcases le_total T (x ^ ε) with h | h
    · exact (hT _ h).trans (le_max_left _ _)
    · have h1 : (x ^ ε) ^ (3 / ε) ≤ (max T 0) ^ (3 / ε) :=
        Real.rpow_le_rpow ht0 (h.trans (le_max_left _ _)) (by positivity)
      have h2 : Real.exp (-c * x ^ ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc (x ^ ε) ^ (3 / ε) * Real.exp (-c * x ^ ε) ≤ (max T 0) ^ (3 / ε) * 1 :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ ≤ _ := by rw [mul_one]; exact le_max_right _ _
  have hE : Real.exp (-c * x ^ ε) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpoly : (x + 1) ^ 3 ≤ 8 * (x ^ 3 + 1) := by
    nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1)), sq_nonneg x]
  have hE0 := (Real.exp_pos (-c * x ^ ε)).le
  calc Real.exp (-c * x ^ ε) * (x + 1) ^ 3 ≤ Real.exp (-c * x ^ ε) * (8 * (x ^ 3 + 1)) :=
        mul_le_mul_of_nonneg_left hpoly hE0
    _ = 8 * ((x ^ ε) ^ (3 / ε) * Real.exp (-c * x ^ ε) + Real.exp (-c * x ^ ε)) := by
        rw [hx3]; ring
    _ ≤ 8 * (max 1 ((max T 0) ^ (3 / ε)) + 1) := by gcongr

end EltQ_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1.H2 := EltQ_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1.key
