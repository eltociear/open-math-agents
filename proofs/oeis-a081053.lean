import OMAStatements.S_oeis_a081053
import Mathlib

namespace Pre0A081053
open OMA.S_oeis_a081053

abbrev B (k : ℕ) : Prop :=
  (4 < k ∧ (k - 4).Prime) ∨ (9 < k ∧ (k - 9).Prime) ∨ (25 < k ∧ (k - 25).Prime) ∨
    (49 < k ∧ (k - 49).Prime)

theorem good_iff (k : ℕ) (hk : k ≤ 108) : Good k ↔ B k := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have hq0 := hq.pos
    have hp10 : p ≤ 10 := by nlinarith
    have hp2 := hp.two_le
    unfold B
    interval_cases p
    · left; exact ⟨by omega, by simpa using hq⟩
    · right; left; exact ⟨by omega, by simpa using hq⟩
    · exact absurd hp (by norm_num)
    · right; right; left; exact ⟨by omega, by simpa using hq⟩
    · exact absurd hp (by norm_num)
    · right; right; right; exact ⟨by omega, by simpa using hq⟩
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
    · exact absurd hp (by norm_num)
  · rintro (⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩ | ⟨h, hq⟩)
    · exact ⟨2, k - 4, by norm_num, hq, by omega⟩
    · exact ⟨3, k - 9, by norm_num, hq, by omega⟩
    · exact ⟨5, k - 25, by norm_num, hq, by omega⟩
    · exact ⟨7, k - 49, by norm_num, hq, by omega⟩

theorem fin : ∀ k ∈ Finset.Icc 1 108, (B k ↔ k ∈ terms) := by
  decide +kernel

end Pre0A081053

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := by
  intro k hk
  rw [Pre0A081053.good_iff k (Finset.mem_Icc.mp hk).2]
  exact Pre0A081053.fin k hk
