import OMAStatements.S_mo_94090
import Mathlib

namespace OMA.P_mo_94090

open OMA.S_mo_94090

theorem ext8 (S T : NumSemigroup8) :
    (∀ n, S.mem n = T.mem n) ↔
      (S.mem 1 = T.mem 1 ∧ S.mem 2 = T.mem 2 ∧ S.mem 3 = T.mem 3 ∧ S.mem 4 = T.mem 4 ∧
        S.mem 5 = T.mem 5 ∧ S.mem 6 = T.mem 6 ∧ S.mem 7 = T.mem 7) := by
  constructor
  · intro h; exact ⟨h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ n
    by_cases hn : 8 ≤ n
    · rw [S.conductor n hn, T.conductor n hn]
    · interval_cases n <;> simp [S.zero_mem, T.zero_mem, *]

theorem part3 (S : NumSemigroup8) (hg : gapCount8 S = 4) :
    (h0ThreeP S = 2 ↔
        (∀ n, S.mem n = semigroup378.mem n) ∨
        (∀ n, S.mem n = semigroup35.mem n) ∨
        (∀ n, S.mem n = semigroup29.mem n)) := by
  rw [ext8, ext8, ext8]
  have m0 := S.zero_mem
  have a11 := S.add_mem 1 1
  have a12 := S.add_mem 1 2
  have a13 := S.add_mem 1 3
  have a14 := S.add_mem 1 4
  have a15 := S.add_mem 1 5
  have a16 := S.add_mem 1 6
  have a22 := S.add_mem 2 2
  have a23 := S.add_mem 2 3
  have a24 := S.add_mem 2 4
  have a25 := S.add_mem 2 5
  have a33 := S.add_mem 3 3
  have a34 := S.add_mem 3 4
  simp only [gapCount8, h0ThreeP, List.range_succ, List.range_zero, List.nil_append,
    List.countP_append, List.countP_cons, List.countP_nil] at hg ⊢
  simp only [Nat.reduceAdd] at a11 a12 a13 a14 a15 a16 a22 a23 a24 a25 a33 a34
  rcases h1 : S.mem 1 <;> rcases h2 : S.mem 2 <;> rcases h3 : S.mem 3 <;>
    rcases h4 : S.mem 4 <;> rcases h5 : S.mem 5 <;> rcases h6 : S.mem 6 <;>
    rcases h7 : S.mem 7 <;>
    simp_all [semigroup378, semigroup35, semigroup29]

end OMA.P_mo_94090

/-- Arithmetic via omega, finite case analysis on the semigroup below 8, and cubic coefficient matching. -/
theorem OMA.solution : type_of% @OMA.S_mo_94090.main := by
  open OMA.S_mo_94090 in
  refine ⟨?_, ?_, ⟨OMA.P_mo_94090.part3, by decide, by decide, by decide⟩, ?_⟩
  · intro g hg P
    have := P.riemann_hurwitz
    simp only [branchCount, hurwitzDim]
    omega
  · refine ⟨rfl, ?_, ?_⟩
    · intro t ht
      refine ⟨⟨12 - 2 * t, t, by omega⟩, rfl, ?_⟩
      simp only [hurwitzDim, branchCount]; omega
    · intro P hP
      have := P.riemann_hurwitz
      simp only [hurwitzDim, branchCount, moduliDim]
      omega
  · intro R _ ⟨i2, h2⟩ ⟨i3, h3⟩ c₂ c₁ c₀
    constructor
    · rintro ⟨r, h⟩
      have e0 := h 0
      have e1 := h 1
      have e2 := h (-1)
      have hc2 : c₂ = -3 * r := by
        linear_combination i2 * (e1 + e2 - 2 * e0) - (c₂ + 3 * r) * h2
      have hc1 : c₁ = 3 * r ^ 2 := by
        linear_combination i2 * (e1 - e2) - (c₁ - 3 * r ^ 2) * h2
      constructor
      · linear_combination (c₂ - 3 * r) * hc2 - 3 * hc1
      · linear_combination (c₂ ^ 2 - 3 * r * c₂ + 9 * r ^ 2) * hc2 - 27 * e0
    · rintro ⟨hA, hB⟩
      refine ⟨-(c₂ * i3), fun x => ?_⟩
      linear_combination (-(c₂ * x ^ 2) - c₁ * x * (1 + 3 * i3) - c₀ * (1 + 3 * i3 + 9 * i3 ^ 2)) * h3
        - 3 * i3 ^ 2 * x * hA - i3 ^ 3 * hB
