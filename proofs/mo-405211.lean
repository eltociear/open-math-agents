import OMAStatements.S_mo_405211
import Mathlib

/-- The alternating sum telescopes by associativity; continuity is closure under composition. -/
theorem OMA.solution : type_of% @OMA.S_mo_405211.main := by
  refine ⟨?_, ?_⟩
  · intro G A _ _ f t
    simp only [OMA.S_mo_405211.d2, OMA.S_mo_405211.d1, mul_assoc]
    abel
  · intro G A _ _ _ _ _ _
    refine ⟨?_, ?_⟩
    · intro f hf
      show Continuous (fun p : G × G => f p.2 - f (p.1 * p.2) + f p.1)
      fun_prop
    · intro c hc
      show Continuous (fun t : G × G × G => c (t.2.1, t.2.2) - c (t.1 * t.2.1, t.2.2)
        + c (t.1, t.2.1 * t.2.2) - c (t.1, t.2.1))
      fun_prop
