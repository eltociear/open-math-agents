import OMAStatements.S_mo_142425
import Mathlib.Tactic

namespace OMA.P_mo_142425
open OMA.S_mo_142425

def wit (r : Int) : CohomologyProfile where
  dimH := fun i d =>
    match i with
    | 0 => 0
    | 1 => if d = r - 1 then 1 else 0
    | 2 => if d = -1 then 1 else 0
    | _ + 3 => 0
  dimSheafH := fun j d =>
    match j with
    | 0 => if d = r - 1 then 1 else 0
    | 1 => if d = -1 then 1 else 0
    | _ + 2 => 0
  dimMod := fun _ => 0
  serre_comparison := fun j hj d => by
    match j, hj with
    | 1, _ => rfl
    | _ + 2, _ => rfl
  exact_euler := fun d => by simp

theorem mod_iff (P : CohomologyProfile) (m : Int) :
    ModuleRegular P m ↔
        SheafRegular P m ∧
        (∀ d : Int, d > m → P.dimH 0 d = 0) ∧
        (∀ d : Int, d ≥ m → P.dimH 1 d = 0) := by
  constructor
  · intro h
    refine ⟨fun j hj d hd => ?_, fun d hd => h 0 d (by simpa using hd),
      fun d hd => h 1 d (by push_cast; omega)⟩
    rw [P.serre_comparison j hj d]
    exact h (j + 1) d (by push_cast; omega)
  · rintro ⟨hs, h0, h1⟩ i d hd
    match i with
    | 0 => exact h0 d (by simpa using hd)
    | 1 => exact h1 d (by push_cast at hd; omega)
    | k + 2 =>
      have := hs (k + 1) (by omega) d (by push_cast at hd ⊢; omega)
      rw [P.serre_comparison (k + 1) (by omega) d] at this
      exact this

end OMA.P_mo_142425

/-- Each part unfolds the definitions: regularity indices shift by one through the Serre
comparison, truncation keeps sheaf data, and an explicit profile witnesses part 5. -/
theorem OMA.solution : type_of% @OMA.S_mo_142425.main := by
  open OMA.S_mo_142425 OMA.P_mo_142425 in
  refine ⟨fun P m h => ((mod_iff P m).1 h).1, mod_iff, ?_, ?_, ?_⟩
  · intro P h0 h1 m
    rw [mod_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, fun d _ => h0 d, fun d _ => h1 d⟩⟩
  · intro P r
    refine ⟨fun m => Iff.rfl, fun hne m hm h => hne ?_⟩
    have := h 1 (r - 1) (by push_cast; omega)
    simp [truncateProfile] at this
    exact this
  · intro r hr
    refine ⟨wit r, ?_, ?_, ?_, ?_⟩
    · intro j hj d hd
      match j, hj with
      | 1, _ =>
        show (if d = -1 then 1 else 0) = 0
        rw [if_neg (by push_cast at hd; omega)]
      | _ + 2, _ => rfl
    · intro h
      have := h 1 (le_refl 1) (-1) (by norm_num)
      simp [wit] at this
    · intro i d hd
      match i with
      | 0 => rfl
      | 1 =>
        show (if d = r - 1 then 1 else 0) = 0
        rw [if_neg (by push_cast at hd; omega)]
      | 2 =>
        show (if d = -1 then 1 else 0) = 0
        rw [if_neg (by push_cast at hd; omega)]
      | _ + 3 => rfl
    · intro m hm h
      have := h 1 (r - 1) (by push_cast; omega)
      simp [wit] at this
