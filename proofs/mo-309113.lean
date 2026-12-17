import OMAStatements.S_mo_309113
import Mathlib

namespace OMA.P_mo_309113
open OMA.S_mo_309113

theorem perv_le (p : Nat → Nat) (hp : IsPerversity p) : ∀ k : Nat, 2 ≤ k → p k ≤ k - 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp [hp.1]
  | succ k hk ih =>
    have := (hp.2 k hk).2
    omega

end OMA.P_mo_309113

open OMA.S_mo_309113 in
/-- Decide the finite example; perversity facts by omega after p k ≤ k-2; duality by case split on the cutoff. -/
theorem OMA.solution : type_of% @OMA.S_mo_309113.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i x
    fin_cases i <;> fin_cases x <;> simp [cwNotStratified]
  · intro h
    have := h ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨⟨0, by decide⟩, by simp [cwNotStratified]⟩ ⟨1, by decide⟩
      (by simp [cwNotStratified])
    simp [cwNotStratified] at this
  · intro p hp
    have hle := OMA.P_mo_309113.perv_le p hp
    refine ⟨hle, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [dualPerv]
    · intro k hk
      have h1 := hp.2 k hk
      have h2 := hle k hk
      have h3 := hle (k+1) (by omega)
      simp only [dualPerv]
      omega
    · intro k hk
      have h2 := hle k hk
      simp only [dualPerv]
      omega
    · intro k hk
      have h2 := hle k hk
      simp only [dualPerv]
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, fun k _ => by simp [zeroPerv]⟩
    · exact ⟨rfl, fun k _ => by simp only [topPerv]; omega⟩
    · exact ⟨rfl, fun k _ => by simp only [lowerMidPerv]; omega⟩
    · exact ⟨rfl, fun k _ => by simp only [upperMidPerv]; omega⟩
    · intro k _; simp [dualPerv, zeroPerv, topPerv]
    · intro k _; simp only [dualPerv, lowerMidPerv, upperMidPerv]; omega
  · intro n p b hn hp hb i hi
    have hpn := OMA.P_mo_309113.perv_le p hp n hn
    simp only [ihSuspBetti]
    rw [show dualPerv p n = n - 2 - p n from rfl]
    split_ifs <;> first | omega | (rw [hb _ (by omega)]; congr 1; omega)
  · refine ⟨by decide, ?_⟩
    intro i hi
    interval_cases i <;> decide
