import OMAStatements.S_mo_81884
import Mathlib

namespace OMA.P_mo_81884

def E1 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
def E2 : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

lemma hΔ1 : E1.Δ = 64 := by
  norm_num [E1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma hΔ2 : E2.Δ = 5 ^ 6 * 64 := by
  norm_num [E2, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

lemma h64 : padicValRat 5 (64 : ℚ) = 0 := by
  have h : padicValRat 5 ((64 : ℕ) : ℚ) = 0 := by
    rw [padicValRat.of_nat]
    norm_cast
    exact padicValNat.eq_zero_of_not_dvd (by norm_num)
  simpa using h

lemma hint : IsIntegral ℚ (Real.sqrt 5) := by
  apply IsIntegral.of_pow (n := 2) two_pos
  have h5 : (Real.sqrt 5) ^ 2 = algebraMap ℚ ℝ 5 := by
    rw [Real.sq_sqrt (by norm_num)]
    simp
  rw [h5]
  exact isIntegral_algebraMap

end OMA.P_mo_81884

open OMA.P_mo_81884 in
/-- Disproof: y² = x³ - x and its twist y² = x³ - 25x become isomorphic over Q(√5), the first has unit discriminant at 5, but every rational model of the second has 5-adic discriminant valuation 6 mod 12. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81884.main) := by
  intro h
  have hfd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) :=
    IntermediateField.finiteDimensional_adjoin
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx]; exact hint)
  obtain ⟨s, hs2⟩ : ∃ s : IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ),
      s * s = ((5 : ℕ) : IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ)) := by
    refine ⟨⟨Real.sqrt 5, IntermediateField.mem_adjoin_simple_self ℚ _⟩, Subtype.ext ?_⟩
    show Real.sqrt 5 * Real.sqrt 5 = ((5 : ℕ) : ℝ)
    rw [Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    norm_num at hs2
  have h4 : s ^ 4 = 25 := by
    have e : s ^ 4 = (s * s) * (s * s) := by ring
    rw [e, hs2]
    norm_num
  have key := h E1 E2 ⟨by rw [hΔ1]; exact isUnit_iff_ne_zero.2 (by norm_num)⟩
    ⟨by rw [hΔ2]; exact isUnit_iff_ne_zero.2 (by norm_num)⟩
    ⟨IntermediateField.adjoin ℚ ({Real.sqrt 5} : Set ℝ), inferInstance, inferInstance, hfd,
      ⟨(Units.mk0 s hs0)⁻¹, 0, 0, 0⟩, by
        ext <;> simp [WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange, E1, E2, h4]⟩
    5 (by norm_num) ⟨1, by rw [one_smul, hΔ1]; exact h64⟩
  obtain ⟨C₂, hC⟩ := key
  rw [WeierstrassCurve.variableChange_Δ, hΔ2] at hC
  have hp5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hu : ((C₂.u⁻¹ : ℚˣ) : ℚ) ≠ 0 := Units.ne_zero _
  have h5 : padicValRat 5 (5 : ℚ) = 1 := by
    exact_mod_cast padicValRat.self (p := 5) (by norm_num)
  rw [padicValRat.mul (pow_ne_zero _ hu) (by norm_num), padicValRat.pow,
    padicValRat.mul (by norm_num) (by norm_num), padicValRat.pow, h5, h64] at hC
  push_cast at hC
  omega
