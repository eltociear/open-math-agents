import OMAStatements.S_mo_321543
import Mathlib.SetTheory.Cardinal.Regular

namespace OMA.P_mo_321543

open Cardinal Ordinal Order

theorem part1 (H : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (IsSuccLimit κ ↔ IsSuccLimit ((2 : Cardinal.{0}) ^ κ))) :
    ℵ_ (ω : Ordinal.{0}) < (2 : Cardinal.{0}) ^ ℵ₀ := by
  have hc : IsSuccLimit ((2 : Cardinal.{0}) ^ ℵ₀) := (H ℵ₀ le_rfl).1 isSuccLimit_aleph0
  have h0 : ℵ₀ < (2 : Cardinal.{0}) ^ ℵ₀ := cantor _
  obtain ⟨o, ho⟩ := mem_range_aleph_iff.2 h0.le
  have hol : IsSuccLimit o := by
    rcases zero_or_succ_or_isSuccLimit o with rfl | ⟨a, rfl⟩ | h
    · rw [aleph_zero] at ho
      exact absurd ho h0.ne
    · first | rw [aleph_succ] at ho | rw [aleph_add_one] at ho
      rw [← ho] at hc
      exact absurd hc (not_isSuccLimit_succ _)
    · exact h
  have hle : ℵ_ (ω : Ordinal.{0}) ≤ (2 : Cardinal.{0}) ^ ℵ₀ :=
    ho ▸ aleph_le_aleph.2 (omega0_le_of_isSuccLimit hol)
  refine lt_of_le_of_ne hle fun heq => ?_
  have h1 := lt_cof_ord_power (a := ℵ₀) (b := (2 : Cardinal.{0})) le_rfl one_lt_two
  rw [← heq, ord_aleph, cof_omega isSuccLimit_omega0, cof_omega0] at h1
  exact lt_irrefl _ h1

theorem part2 (H : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (IsSuccLimit κ ↔ IsSuccLimit ((2 : Cardinal.{0}) ^ κ))) :
    ∃ κ : Cardinal.{0}, IsStrongLimit κ ∧ IsSingular κ ∧ succ κ < (2 : Cardinal.{0}) ^ κ := by
  have hSL : IsStrongLimit (ℶ_ (ω : Ordinal.{0})) :=
    isStrongLimit_beth.2 isSuccLimit_omega0.isSuccPrelimit
  have hlt : ℵ₀ < ℶ_ (ω : Ordinal.{0}) := by
    rw [← beth_zero]
    exact beth_lt_beth.2 omega0_pos
  have hsing : IsSingular (ℶ_ (ω : Ordinal.{0})) := by
    refine IsSingular.of_not_isRegular hlt.le fun hreg => ?_
    have hi : IsInaccessible (ℶ_ (ω : Ordinal.{0})) := isInaccessible_def.2 ⟨hlt, hreg, hSL⟩
    have hω : ω < (ℶ_ (ω : Ordinal.{0})).ord := by
      have h3 := ord_lt_ord.2 hlt
      rwa [ord_aleph0] at h3
    have h2 := beth_strictMono hω
    rw [hi.beth_ord] at h2
    exact lt_irrefl _ h2
  refine ⟨_, hSL, hsing, ?_⟩
  have hpow : IsSuccLimit ((2 : Cardinal.{0}) ^ ℶ_ (ω : Ordinal.{0})) :=
    (H _ hlt.le).1 hSL.isSuccLimit
  refine lt_of_le_of_ne (Order.succ_le_of_lt (cantor _)) fun heq => ?_
  rw [← heq] at hpow
  exact not_isSuccLimit_succ _ hpow

end OMA.P_mo_321543

/-- 2^ℵ₀ is a limit cardinal of uncountable cofinality hence above ℵ_ω; ℶ_ω is singular strong limit with 2^ℶ_ω a limit. -/
theorem OMA.solution : type_of% @OMA.S_mo_321543.main := fun H =>
  ⟨OMA.P_mo_321543.part1 H, OMA.P_mo_321543.part2 H⟩
