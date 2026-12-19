import OMAStatements.S_mo_184648
import Mathlib

namespace OMA.P_mo_184648
open OMA.S_mo_184648

theorem part1 (a b c d : Nat) : onCone a b c d ↔
      ∃ r i j k l, normal a b c d r i j k l ∧
        ∀ r' i' j' k' l', normal a b c d r' i' j' k' l' →
          r'=r ∧ i'=i ∧ j'=j ∧ k'=k ∧ l'=l := by
  constructor
  · rintro ⟨i, j, k, l, h1, h2, h3, h4⟩
    refine ⟨a % 5, a / 5, b / 5, c / 5, d / 5, ?_, ?_⟩
    · unfold normal; omega
    · intro r' i' j' k' l' h; unfold normal at h; omega
  · rintro ⟨r, i, j, k, l, ⟨h0, h1, h2, h3, h4⟩, -⟩
    refine ⟨(i : Int) + r + (i + j + k + l), (j : Int) + r + (i + j + k + l),
      (k : Int) + r + (i + j + k + l), (l : Int) + r + (i + j + k + l), ?_, ?_, ?_, ?_⟩ <;> omega

theorem r_assoc {K : Type} [Lean.Grind.CommRing K] (x y z : K) : x*(y*z) = x*y*z := by grind
theorem r_swap {K : Type} [Lean.Grind.CommRing K] (x y z : K) : x*(y*z) = y*x*z := by grind
theorem r_comm {K : Type} [Lean.Grind.CommRing K] (x y : K) : x*y = y*x := by grind
theorem r_pow5 {K : Type} [Lean.Grind.CommRing K] (x : K) : x*(x*(x*(x*x))) = x^5 := by grind
theorem r_one {K : Type} [Lean.Grind.CommRing K] (x : K) : 1*x = x := by grind

end OMA.P_mo_184648

/-- Part 1 is residue arithmetic mod 5 (omega). Part 2: if w ≠ 0 the equalities force a=b=c=d=1 and then φ⁵=(−5)⁵; so w=0, t⁵=0 gives t=0, and the vanishing triple products force two zero coordinates. -/
theorem OMA.solution : type_of% @OMA.S_mo_184648.main := by
  refine ⟨OMA.P_mo_184648.part1, ?_⟩
  intro K _ hzd hcan φ a b c d t hφ h1 h5
  have h3 : ∀ x y z : K, x*y*z = 0 → x = 0 ∨ y = 0 ∨ z = 0 := by
    intro x y z h
    rcases (hzd _ _).1 h with h | h
    · rcases (hzd _ _).1 h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  constructor
  · rintro ⟨w, hw, hb, hc, hd, he, hf⟩
    have hw0 : w = 0 := by
      by_contra hne
      have ha0 : a ≠ 0 := fun h => hne (by rw [← hw, h]; grind)
      have hb0 : b ≠ 0 := fun h => hne (by rw [← hw, h]; grind)
      have hc0 : c ≠ 0 := fun h => hne (by rw [← hw, h]; grind)
      have hd0 : d ≠ 0 := fun h => hne (by rw [← hw, h]; grind)
      have hcd : c*d ≠ 0 := fun h => ((hzd c d).1 h).elim hc0 hd0
      have had : a*d ≠ 0 := fun h => ((hzd a d).1 h).elim ha0 hd0
      have hab' : a*b ≠ 0 := fun h => ((hzd a b).1 h).elim ha0 hb0
      have habc : a*b*c ≠ 0 := fun h => ((hzd (a*b) c).1 h).elim hab' hc0
      have eab : a = b := hcan a b (c*d) hcd (by
        rw [OMA.P_mo_184648.r_assoc, OMA.P_mo_184648.r_assoc, hc, hb])
      have ecb : c = b := hcan c b (a*d) had (by
        rw [OMA.P_mo_184648.r_swap, OMA.P_mo_184648.r_swap, hc, hd])
      have edc : d = c := hcan d c (a*b) hab' (by
        rw [OMA.P_mo_184648.r_comm d, OMA.P_mo_184648.r_comm c, hd, he])
      have ed1 : d = 1 := hcan d 1 (a*b*c) habc (by
        rw [OMA.P_mo_184648.r_comm d, OMA.P_mo_184648.r_one, hw, he])
      subst ed1
      subst edc
      subst ecb
      subst eab
      apply hφ
      grind
    subst hw0
    have ht5 : t^5 = 0 := by rw [h5, hw]
    have ht : t = 0 := by
      have e1 : t * (t * (t * (t * t))) = 0 := by rw [← ht5]; exact OMA.P_mo_184648.r_pow5 t
      rcases (hzd _ _).1 e1 with h | h
      · exact h
      rcases (hzd _ _).1 h with h | h
      · exact h
      rcases (hzd _ _).1 h with h | h
      · exact h
      rcases (hzd _ _).1 h with h | h <;> exact h
    refine ⟨ht, ?_⟩
    unfold OMA.S_mo_184648.twoZero
    rcases h3 _ _ _ he with h | h | h
    · rcases h3 _ _ _ hb with h' | h' | h' <;> tauto
    · rcases h3 _ _ _ hc with h' | h' | h' <;> tauto
    · rcases h3 _ _ _ hd with h' | h' | h' <;> tauto
  · rintro ⟨rfl, hz⟩
    unfold OMA.S_mo_184648.twoZero at hz
    refine ⟨0, ?_⟩
    rcases hz with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      subst ha hb <;> grind
