import OMAStatements.S_mo_380427
import Mathlib

namespace OMA.P_mo_380427
open OMA.S_mo_380427

theorem pos0 : intPosPart 0 = 0 := rfl

theorem inv {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) : mutate (mutate B k) k = B := by
  funext i j
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [mutate, hi, hj]
  ring

theorem skew {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutate B k) := by
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp [mutate, hi, hj, hB i j, hB i k, hB k j]
  all_goals first | ring1 | linarith [hB k k]

theorem comm {n : Nat} (B : Fin n → Fin n → Int) (k1 k2 : Fin n) (hB : IsSkewSymm B)
    (h0 : B k1 k2 = 0) (hk : k1 ≠ k2) :
    mutate (mutate B k1) k2 = mutate (mutate B k2) k1 := by
  have h0' : B k2 k1 = 0 := by rw [hB, h0, neg_zero]
  have hk' : k2 ≠ k1 := Ne.symm hk
  funext i j
  by_cases hi1 : i = k1
  · simp only [hi1]
    by_cases hj1 : j = k1
    · simp [mutate, hj1, hk, hk']; ring
    by_cases hj2 : j = k2
    · simp [mutate, hj2, hk, hk', h0, h0', pos0]
    simp [mutate, hk, hk', hj1, hj2, h0, h0', pos0]
  by_cases hi2 : i = k2
  · simp only [hi2]
    by_cases hj1 : j = k1
    · simp [mutate, hj1, hk, hk', h0, h0', pos0]
    by_cases hj2 : j = k2
    · simp [mutate, hj2, hk, hk']; ring
    simp [mutate, hk, hk', hj1, hj2, h0, h0', pos0]
  by_cases hj1 : j = k1
  · simp [mutate, hj1, hk, hk', hi1, hi2, h0, h0', pos0]
  by_cases hj2 : j = k2
  · simp [mutate, hj2, hk, hk', hi1, hi2, h0, h0', pos0]
  simp [mutate, hk, hk', hi1, hi2, hj1, hj2, h0, h0', pos0]
  ring

end OMA.P_mo_380427

open OMA.P_mo_380427 OMA.S_mo_380427 in
/-- Mutation laws by case analysis on the indices; the Gr(2,5)/Gr(3,6) seed statements are finite
kernel computations and the Plücker relation is a ring identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_380427.main := by
  refine ⟨fun n B k hB => ⟨skew B k hB, inv B k⟩, fun n B k1 k2 hB h0 hk => comm B k1 k2 hB h0 hk,
    ⟨by unfold IsSkewSymm; decide +kernel, by decide +kernel, ?_⟩,
    by unfold IsSkewSymm; decide +kernel⟩
  intro v1 v2 v3 v4; simp only [det2]; ring
