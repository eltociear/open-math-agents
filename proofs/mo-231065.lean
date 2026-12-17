import OMAStatements.S_mo_231065
import Mathlib

namespace OMA.P_mo_231065
open OMA.S_mo_231065

theorem dep2 {K I : Type} [Field K] (u v : I → K) :
    LinDep2 u v ↔ ∀ i j : I, plucker2 u v i j = 0 := by
  constructor
  · rintro ⟨a, b, hab, h⟩ i j
    unfold plucker2
    have hab' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hc; push_neg at hc; exact hab (by rw [hc.1, hc.2])
    rcases hab' with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination (v j) * h i - (v i) * h j
    · apply mul_left_cancel₀ hb
      linear_combination (-(u j)) * h i + (u i) * h j
  · intro h
    by_cases hu : ∀ i, u i = 0
    · exact ⟨1, 0, by simp, fun i => by simp [hu i]⟩
    · push_neg at hu
      obtain ⟨i0, hi0⟩ := hu
      refine ⟨v i0, -u i0, by simp [hi0], fun j => ?_⟩
      have := h i0 j
      unfold plucker2 at this
      linear_combination -this

theorem dep3 {K I : Type} [Field K] (u v w : I → K) :
    LinDep3 u v w ↔ ∀ i j k : I, plucker3 u v w i j k = 0 := by
  constructor
  · rintro ⟨a, b, c, habc, h⟩ i j k
    unfold plucker3
    have h' : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra hc; push_neg at hc; exact habc (by rw [hc.1, hc.2.1, hc.2.2])
    rcases h' with ha | hb | hc
    · apply mul_left_cancel₀ ha
      linear_combination (v j * w k - v k * w j) * h i - (v i * w k - v k * w i) * h j +
        (v i * w j - v j * w i) * h k
    · apply mul_left_cancel₀ hb
      linear_combination (-(u j * w k - u k * w j)) * h i + (u i * w k - u k * w i) * h j -
        (u i * w j - u j * w i) * h k
    · apply mul_left_cancel₀ hc
      linear_combination (u j * v k - u k * v j) * h i - (u i * v k - u k * v i) * h j +
        (u i * v j - u j * v i) * h k
  · intro h
    by_cases h2 : LinDep2 u v
    · obtain ⟨a, b, hab, hh⟩ := h2
      refine ⟨a, b, 0, ?_, fun i => by simp [hh i]⟩
      intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, e.2.1⟩
    · rw [dep2] at h2
      push_neg at h2
      obtain ⟨i0, j0, hij⟩ := h2
      refine ⟨v i0 * w j0 - v j0 * w i0, u j0 * w i0 - u i0 * w j0, plucker2 u v i0 j0, ?_,
        fun k => ?_⟩
      · intro e; simp only [Prod.mk.injEq] at e; exact hij e.2.2
      · have := h i0 j0 k
        unfold plucker3 at this
        unfold plucker2
        linear_combination this

end OMA.P_mo_231065

open OMA.S_mo_231065 OMA.P_mo_231065 in
/-- Dependence iff vanishing minors via explicit cofactor combinations; the remaining parts are polynomial identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_231065.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K I _ u v w
    refine ⟨dep2 u v, dep3 u v w, fun hn => ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨a, b, hab, h⟩
      apply hn
      refine ⟨a + b, b, ?_, fun i => by linear_combination h i⟩
      intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢
      exact ⟨by linear_combination e.1 - e.2, e.2⟩
    · rintro ⟨a, b, hab, h⟩
      apply hn
      refine ⟨b, a + b, ?_, fun i => by linear_combination h i⟩
      intro e; apply hab; simp only [Prod.mk.injEq] at e ⊢
      exact ⟨by linear_combination e.2 - e.1, e.1⟩
    · intro i j k; unfold plucker3; ring
  · intro K I _ u0 w v3 t i j k; unfold plucker3; ring
  · intro K I _ p0 w1 w2 q1 q2 ε lam i j k
    constructor <;> (unfold plucker3; ring)
  · intro K I _ p0 w q t1 t2 t3 i j k; unfold plucker3; ring
