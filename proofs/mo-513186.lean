import OMAStatements.S_mo_513186
import Mathlib
/-- Take k = n+1 for the tests; for the charts, fix the unique center p and a chart i with 2^k = 0 there, then the test at level n = k fails since 2^k mod 2^(k+1) = 2^k ≠ 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  have htest : ∀ n, OMA.S_mo_513186.emptyAfterInvertingTwo (OMA.S_mo_513186.test n) := by
    intro n
    refine ⟨n + 1, ?_⟩
    simp [OMA.S_mo_513186.test]
  refine ⟨htest, ?_⟩
  intro Center Chart inside eq hcov hchart hsub H
  obtain ⟨p0, -⟩ := H 0 (htest 0)
  obtain ⟨i, hi⟩ := hcov p0
  obtain ⟨k, hk⟩ := hchart i
  obtain ⟨p1, hp1⟩ := H k (htest k)
  have := hp1 i (hsub p0 p1 ▸ hi) _ _ hk
  simp only [OMA.S_mo_513186.test, mul_one, mul_zero, Nat.zero_mod] at this
  rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))] at this
  exact absurd this (by positivity)
