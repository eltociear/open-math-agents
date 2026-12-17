import OMAStatements.S_mo_122309
import Mathlib

namespace OMA.P_mo_122309
open OMA.S_mo_122309

lemma popLast_some {R : Type} (r : R) (rest : List R) :
    ∃ init last, popLast (r :: rest) = some (init, last) := by
  induction rest generalizing r with
  | nil => exact ⟨[], r, rfl⟩
  | cons r2 rest ih =>
    obtain ⟨init, last, h⟩ := ih r2
    refine ⟨r :: init, last, ?_⟩
    show (match popLast (r2 :: rest) with
      | none => none
      | some (init, last) => some (r :: init, last)) = _
    rw [h]

end OMA.P_mo_122309

open OMA.S_mo_122309 OMA.P_mo_122309 in
/-- Group-theoretic splitting via ε∘η = id, direct case analysis of the bar face maps
(list position k vs. last element), and associativity for the cyclic identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_122309.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S addR negR zeroR addS negS zeroS η ε hassoc hid hinv hS hεadd hεneg hεη
    refine ⟨fun x => by rw [hεη], fun x => ⟨?_, ?_⟩⟩
    · refine ⟨ε x, addR (negR (η (ε x))) x, ?_, ?_⟩
      · rw [← hassoc, (hinv _).1, (hid _).2]
      · rw [hεadd, hεneg, hεη, (hS _).1]
    · intro s1 s2 k1 k2 h hk1 hk2
      have h1 := congrArg ε h
      rw [hεadd, hεadd, hεη, hεη, hk1, hk2, (hS _).2, (hS _).2] at h1
      subst h1
      refine ⟨rfl, ?_⟩
      have h2 := congrArg (addR (negR (η s1))) h
      rw [← hassoc, ← hassoc, (hinv _).2, (hid _).2, (hid _).2] at h2
      exact h2
  · intro R N mul one actL hone
    refine ⟨?_, ?_⟩
    · rintro ⟨r0, rs, n⟩
      simp [extraDeg, barFace, hone]
    · rintro k ⟨r0, rs, n⟩ hx
      simp only at hx
      cases rs with
      | nil => exact absurd rfl hx
      | cons r rest =>
        cases k with
        | zero => simp [extraDeg, barFace, listMulAt]
        | succ j =>
          obtain ⟨init, last, hp⟩ := popLast_some r rest
          by_cases hj : j + 1 < (r :: rest).length
          · have hj' : j + 1 + 1 < (r0 :: r :: rest).length := by simp at hj ⊢; omega
            simp only [extraDeg, barFace, hj, hj', if_true, listMulAt]
          · have hj' : ¬ j + 1 + 1 < (r0 :: r :: rest).length := by simp at hj ⊢; omega
            have hp2 : popLast (r0 :: r :: rest) = some (r0 :: init, last) := by
              show (match popLast (r :: rest) with
                | none => none
                | some (init, last) => some (r0 :: init, last)) = _
              rw [hp]
            simp only [extraDeg, barFace, hj, hj', if_false, hp, hp2]
  · intro R mul one hassoc hone
    refine ⟨fun r => ⟨(hone r).2, (hone r).1⟩, fun x => ⟨?_, ?_, ?_⟩, fun f x => ?_⟩
    · simp [cycFace1_0, cycFace2_1, cycFace2_0, hassoc]
    · simp [cycFace1_0, cycFace1_1, cycFace2_2, cycFace2_0, hassoc]
    · simp [cycFace1_1, cycFace2_2, cycFace2_1, hassoc]
    · simp only [hhBound12, hhBound1, cycFace1_0, cycFace1_1, cycFace2_0, cycFace2_1,
        cycFace2_2, hassoc]
      ring
  · intro R mul one hassoc hone
    refine ⟨⟨(hone one).1, (hone one).1⟩, ?_, ?_⟩
    · rintro u u' v v' ⟨h1, h2⟩ ⟨h3, h4⟩
      constructor
      · rw [hassoc, ← hassoc v v' u', h3, (hone _).1, h1]
      · rw [hassoc, ← hassoc u' u v, h2, (hone _).1, h4]
    · rintro u v1 v2 ⟨h1, h2⟩ ⟨h3, h4⟩
      calc v1 = mul v1 one := ((hone v1).2).symm
        _ = mul v1 (mul u v2) := by rw [h3]
        _ = mul (mul v1 u) v2 := (hassoc _ _ _).symm
        _ = v2 := by rw [h2, (hone _).1]
