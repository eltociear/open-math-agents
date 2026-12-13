import OMAStatements.S_mo_98068
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_98068

theorem red (R : Type) [CommRing R] (h : OMA.S_mo_98068.IsSemisimpleRing R) : IsReduced R := by
  constructor
  intro x hx
  obtain ⟨J, hJ1, hJ2⟩ := h (Ideal.span {x})
  have h1 : (1 : R) ∈ Ideal.span {x} ⊔ J := by rw [hJ2]; trivial
  obtain ⟨y, hy, j, hj, hyj⟩ := Submodule.mem_sup.mp h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  have h2 : x * j ∈ Ideal.span {x} ⊓ J :=
    ⟨Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), Ideal.mul_mem_left _ _ hj⟩
  rw [hJ1] at h2
  have h3 : x * j = 0 := by simpa using h2
  have h4 : x = a * x ^ 2 := by linear_combination (-x) * hyj + h3
  obtain ⟨n, hn⟩ := hx
  induction n with
  | zero =>
    have h5 : (1 : R) = 0 := by simpa using hn
    calc x = x * 1 := (mul_one x).symm
      _ = 0 := by rw [h5, mul_zero]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simpa using hn
    · apply ih
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      calc x ^ (m + 1) = x ^ m * x := pow_succ x m
        _ = x ^ m * (a * x ^ 2) := by rw [← h4]
        _ = a * x ^ (m + 1 + 1) := by ring
        _ = 0 := by rw [hn, mul_zero]

end OMA.P_mo_98068

/-- A complement of span{x} gives x = a x^2, killing nilpotents; conversely a reduced finite-dimensional algebra is Artinian reduced, hence a semisimple ring with complemented ideal lattice. -/
theorem OMA.solution : type_of% @OMA.S_mo_98068.main := by
  refine ⟨OMA.P_mo_98068.red, ?_⟩
  intro k R _ _ _ _
  refine ⟨OMA.P_mo_98068.red R, ?_⟩
  intro hred I
  have hA : IsArtinianRing R := IsArtinianRing.of_finite k R
  have hS : IsSemisimpleRing R := IsArtinianRing.isSemisimpleRing_of_isReduced R
  obtain ⟨J, hJ⟩ := exists_isCompl I
  exact ⟨J, hJ.inf_eq_bot, hJ.sup_eq_top⟩
