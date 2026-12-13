import OMAStatements.S_mo_304404
import Mathlib

/-- The symbol vanishes at k = 0 so the operator kills the indicator of 0; on mean-zero data the two rpow factors cancel; the integral is the standard exponential integral. -/
theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  intro lam α hα h0 hpos
  have ha : α / 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    have h := @hinj (fun k => if k = 0 then 1 else 0) (fun _ => 0) (by
      funext k
      simp only [OMA.S_mo_304404.spectralFracLap]
      by_cases hk : k = 0
      · subst hk
        rw [h0, Real.zero_rpow ha]
        simp
      · simp [hk])
    have h' := congrFun h 0
    simp at h'
  · intro c hc
    constructor
    · funext k
      simp only [OMA.S_mo_304404.spectralFracLap, OMA.S_mo_304404.spectralGreen]
      by_cases hk : k = 0
      · subst hk
        simp [hc]
      · rw [if_neg hk, ← mul_assoc, ← Real.rpow_add (hpos k (Nat.pos_of_ne_zero hk)),
          add_neg_cancel, Real.rpow_zero, one_mul]
    · funext k
      simp only [OMA.S_mo_304404.spectralFracLap, OMA.S_mo_304404.spectralGreen]
      by_cases hk : k = 0
      · subst hk
        simp [hc]
      · rw [if_neg hk, ← mul_assoc, ← Real.rpow_add (hpos k (Nat.pos_of_ne_zero hk)),
          neg_add_cancel, Real.rpow_zero, one_mul]
  · intro k hk
    have hb : 0 < lam k ^ (α / 2) := Real.rpow_pos_of_pos (hpos k hk) _
    have h := integral_exp_mul_Ioi (a := -(lam k) ^ (α / 2)) (by linarith) 0
    rw [h, mul_zero, Real.exp_zero, Real.rpow_neg (hpos k hk).le, neg_div_neg_eq, one_div]
