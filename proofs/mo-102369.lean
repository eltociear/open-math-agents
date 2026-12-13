import OMAStatements.S_mo_102369
import Mathlib

namespace OMA.P_mo_102369

open MeasureTheory Filter

theorem key {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (I_mol : ℕ → ℝ) (I : ℝ) (ε δ : ℕ → ℝ)
    (h : (∑' i : ℕ, μ {ω | ε i < |X i ω - I_mol i|}) ≠ ⊤)
    (hε : Tendsto ε atTop (nhds 0)) (hδ : Tendsto δ atTop (nhds 0))
    (hI : ∀ i, |I_mol i - I| ≤ δ i) :
    ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) atTop (nhds I) := by
  filter_upwards [ae_eventually_notMem h] with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  have hsum : Tendsto (fun i => ε i + δ i) atTop (nhds 0) := by
    simpa using hε.add hδ
  refine squeeze_zero' (Eventually.of_forall fun i => dist_nonneg) ?_ hsum
  filter_upwards [hω] with i hi
  simp only [Set.mem_setOf_eq, not_lt] at hi
  rw [Real.dist_eq]
  calc |X i ω - I| = |(X i ω - I_mol i) + (I_mol i - I)| := by
        congr 1; ring
    _ ≤ |X i ω - I_mol i| + |I_mol i - I| := abs_add_le _ _
    _ ≤ ε i + δ i := add_le_add hi (hI i)

end OMA.P_mo_102369

/-- Borel-Cantelli: eventually outside the bad events, then squeeze by `ε i + δ i` -/
theorem OMA.solution : type_of% @OMA.S_mo_102369.main := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ X I_mol I ε δ h hε hδ hI
    exact OMA.P_mo_102369.key μ X I_mol I ε δ h hε hδ hI
  · intro Ω _ μ X I_mol I ε δ h hε hδ hI
    refine OMA.P_mo_102369.key μ X I_mol I ε δ ?_ hε hδ hI
    have hs : Summable (fun i : ℕ => (((i : ℝ) + 1) ^ 2)⁻¹) := by
      have h0 := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
      simpa using h0
    have h2 : (∑' i : ℕ, ENNReal.ofReal ((((i : ℝ) + 1) ^ 2)⁻¹)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top h2 (ENNReal.tsum_le_tsum h)
