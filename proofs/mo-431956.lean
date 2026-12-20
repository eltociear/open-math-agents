import OMAStatements.S_mo_431956
import Mathlib
open OMA.S_mo_431956 in
/-- Every part is pointwise: index shifts give the explicit witnesses (c(i±1), a(i-1), b(i+1), a(n+1)), and constant u is not a shift / not zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_431956.main := by
  intro K _ u hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    constructor
    · intro h
      refine ⟨fun i n => c (i+1) n, fun i n => c (i-1) n, ?_⟩
      funext i n
      simp only [first, X]
      split_ifs with h1 h2
      · congr 1; omega
      · congr 1; omega
      · have : i = 0 := by omega
        subst this; exact h n
    · rintro ⟨a, b, rfl⟩ j
      simp [first, X]
  · intro a b
    constructor
    · intro h
      refine ⟨fun i n => a (i-1) n, fun i n => b (i+1) n, ?_, ?_⟩
      · funext i n
        simp only [Y]
        split_ifs with h1
        · simp
        · have := congrFun (congrFun h (i+1)) n
          simp only [first, X, O] at this
          rw [if_neg (by omega), if_pos (by omega)] at this
          simpa using this
      · funext i n
        simp only [X]
        split_ifs with h1
        · simp
        · have := congrFun (congrFun h (i-1)) n
          simp only [first, X, O] at this
          rw [if_pos (by omega)] at this
          simpa using this
    · rintro ⟨p, q, rfl, rfl⟩
      funext i n
      simp only [first, X, Y, O]
      split_ifs <;> first | rfl | omega
  · intro a
    constructor
    · intro h
      refine ⟨fun i n => a (i-1) n, ?_⟩
      funext i n
      simp only [Y]
      split_ifs with h1
      · simp
      · have := congrFun (congrFun h (i+1)) n
        simp only [X, O] at this
        rw [if_pos (by omega)] at this
        simpa using this
    · rintro ⟨p, rfl⟩
      funext i n
      simp only [X, Y, O]
      split_ifs <;> first | rfl | omega
  · intro a
    constructor
    · intro h
      refine ⟨fun i n => a (i+1) n, ?_⟩
      funext i n
      simp only [X]
      split_ifs with h1
      · simp
      · have := congrFun (congrFun h (i-1)) n
        simp only [Y, O] at this
        rw [if_pos (by omega)] at this
        simpa using this
    · rintro ⟨p, rfl⟩
      funext i n
      simp only [X, Y, O]
      split_ifs <;> first | rfl | omega
  · refine ⟨fun _ => u, z, ?_, ?_⟩
    · funext n; cases n <;> rfl
    · rintro ⟨p, hp, -⟩
      exact hu (congrFun hp 0)
  · refine ⟨z, fun _ => u, ?_, ?_⟩
    · funext n; cases n <;> rfl
    · rintro ⟨q, -, hq⟩
      exact hu (congrFun hq 0)
  · intro a
    constructor
    · intro h
      refine ⟨fun n => a (n+1), ?_⟩
      funext n; cases n
      · exact h
      · rfl
    · rintro ⟨b, rfl⟩; rfl
