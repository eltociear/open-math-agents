import OMAStatements.S_mo_487624
import Mathlib

namespace OMA.P_mo_487624

open OMA.S_mo_487624

def pD4 : Poly2 := fun i j => if i = 3 ∧ j = 0 then 1 else 0
def pE7 : Poly2 := fun i j => if i = 1 ∧ j = 2 then 1 else if i = 5 ∧ j = 0 then -1 else 0
def pX9 : Poly2 := fun i j => if i = 4 ∧ j = 0 then 1 else 0
def pJ10 : Poly2 := fun i j => if i = 0 ∧ j = 3 then 1 else if i = 6 ∧ j = 0 then 1 else 0

theorem blow_Ak (k : Nat) (hk : 3 ≤ k) : blowupChartX (polyAk k) 2 = polyAk (k - 2) := by
  funext a b
  simp only [blowupChartX, polyAk]
  split_ifs <;> omega

theorem resolve (k : Nat) (hk : 1 ≤ k) :
    ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | h3
    · intro h
      have := h.1
      simp [iterBlowupX2, blowupChartX, polyAk] at this
    · intro h
      have := h.2.1
      simp [iterBlowupX2, blowupChartX, polyAk, dx] at this
    · have e : (k + 1) / 2 = (k - 2 + 1) / 2 + 1 := by omega
      rw [e, iterBlowupX2, blow_Ak k h3]
      exact ih (k - 2) (by omega) (by omega)

end OMA.P_mo_487624

/-- Explicit coefficient checks: A_k blow-up recursion with strong induction, and explicit monomial witnesses for D4/E6/E7/E8/X9/J10. -/
theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  open OMA.S_mo_487624 OMA.P_mo_487624 in
  refine ⟨?_, ?_, ?_⟩
  · intro f
    simp only [IsSingularAtOrigin, VanishesOrder, dx, dy]
    constructor
    · rintro ⟨h0, h1, h2⟩ i j hij
      rcases (by omega : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0
      · simpa using h1
      · simpa using h2
    · intro h
      refine ⟨h 0 0 (by omega), ?_, ?_⟩
      · simp [h 1 0 (by omega)]
      · simp [h 0 1 (by omega)]
  · intro k hk
    refine ⟨⟨fun i j hij => ?_, 0, 2, rfl, by simp [polyAk]⟩, blow_Ak k, resolve k hk⟩
    simp only [polyAk]; split_ifs <;> omega
  · refine ⟨pD4, pD4, pE7, pE7, pX9, pJ10, ?_⟩
    have mD4 : HasMultiplicity pD4 3 :=
      ⟨fun i j h => by simp only [pD4]; split_ifs <;> omega, 3, 0, rfl, by simp [pD4]⟩
    have nD4 : ¬ IsSingularAtOrigin (blowupChartX pD4 3) := by
      intro h; have := h.1; simp [blowupChartX, pD4] at this
    have mE7 : HasMultiplicity pE7 3 :=
      ⟨fun i j h => by simp only [pE7]; split_ifs <;> omega, 1, 2, rfl, by simp [pE7]⟩
    have m2E7 : HasMultiplicity (blowupChartX pE7 3) 2 :=
      ⟨fun i j h => by simp only [blowupChartX, pE7]; split_ifs <;> omega, 0, 2, rfl,
        by simp [blowupChartX, pE7]⟩
    have nE7 : ¬ IsSingularAtOrigin (blowupChartX (blowupChartX pE7 3) 2) := by
      intro h; have := h.1; simp [blowupChartX, pE7] at this
    have nE8 : ¬ IsSingularAtOrigin (blowupChartY (blowupChartX pE7 3) 2) := by
      intro h; have := h.1; simp [blowupChartX, blowupChartY, pE7] at this
    have mX9 : HasMultiplicity pX9 4 :=
      ⟨fun i j h => by simp only [pX9]; split_ifs <;> omega, 4, 0, rfl, by simp [pX9]⟩
    have mJ : HasMultiplicity pJ10 3 :=
      ⟨fun i j h => by simp only [pJ10]; split_ifs <;> omega, 0, 3, rfl, by simp [pJ10]⟩
    have mJ' : HasMultiplicity (blowupChartX pJ10 3) 3 :=
      ⟨fun i j h => by simp only [blowupChartX, pJ10]; split_ifs <;> omega, 0, 3, rfl,
        by simp [blowupChartX, pJ10]⟩
    exact ⟨mD4, nD4, mD4, nD4, mE7, m2E7, nE7, mE7, m2E7, nE8, mX9, mJ, mJ'⟩
