import OMAStatements.S_mo_456080
import Mathlib

namespace OMA.P_mo_456080
open OMA.S_mo_456080

theorem homog_cases {x : Cochain} {d : Nat} (h : IsHomog x d) :
    (d = 0 ∧ x = (x.1, x.2.1, 0)) ∨ (d = 1 ∧ x = (0, 0, x.2.2)) := by
  obtain ⟨a, b, c⟩ := x
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; simp_all
  · right; simp_all

end OMA.P_mo_456080

open OMA.S_mo_456080 OMA.P_mo_456080 in
/-- Every identity is a polynomial identity in the three coordinates, checked componentwise by ring after splitting homogeneous degrees. -/
theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, b, c⟩; simp [diff, cZero]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [cup, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩; simp [cup, cOne]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, cup, cAdd, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, cup, cup1, cAdd, cSub, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [cup, cup1, cAdd, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · intro H
    have := H e0 e01 0 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl, rfl⟩)
    simp [cup, e0, e01, cSmul, koszulSign] at this
  · simp [cup, e0, e01]
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ dx dy hx hy
    rcases hx with ⟨rfl, hc⟩ | ⟨rfl, ha, hb⟩ <;> rcases hy with ⟨rfl, hf⟩ | ⟨rfl, hd, he⟩ <;>
    simp only at * <;> subst_vars <;>
    simp only [symCup, cup, cAdd, cSmul, koszulSign, Prod.mk.injEq] <;> norm_num <;>
    ring_nf <;> simp
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, symCup, cup, cAdd, cSmul, cSgn, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩
    simp only [diff, symCup, cup, cup1, cAdd, cSub, cSmul, cSgn, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · simp only [symCup, cup, cAdd, cSmul, e0, e01, ne_eq, Prod.mk.injEq]; norm_num
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩
    simp only [diff, symCup, cup, m3, cAdd, cSub, cSmul, cSgn, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ ⟨g, h, i⟩ dx dy dz hx hy hz
    rcases hx with ⟨rfl, hc⟩ | ⟨rfl, ha, hb⟩ <;> rcases hy with ⟨rfl, hf⟩ | ⟨rfl, hd, he⟩ <;>
    rcases hz with ⟨rfl, hi⟩ | ⟨rfl, hg, hh⟩ <;>
    simp only at * <;> subst_vars <;>
    simp only [m3, cAdd, cSmul, cZero, koszulSign, Prod.mk.injEq] <;> norm_num <;>
    ring_nf <;> simp
  · intro q; simp [diff, sdrI, cZero]
  · rfl
  · intro q₁ q₂
    simp only [sdrI, cup, symCup, cAdd, cSmul, Prod.mk.injEq]
    (try ring_nf) <;> (try simp)
  · rintro ⟨a, b, c⟩; simp [sdrP, diff]
  · intro q; simp only [sdrP, sdrI]; ring
  · rintro ⟨a, b, c⟩
    simp only [diff, sdrH, sdrI, sdrP, cAdd, cSub, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> ring
