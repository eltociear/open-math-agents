import OMAStatements.S_mo_280693
import Mathlib
namespace OMA.P_mo_280693
open OMA.S_mo_280693

lemma shriek_eq (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) :
    Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive) := by
  rw [Y.projection, Y.purity, C.commute, C.twist_add, sub_eq_add_neg]

lemma eff_total (C : Calculus) (f : Row C → C.Obj) (rows : List (Row C)) :
    C.eff (total C f rows) ↔ ∀ r ∈ rows, C.eff (f r) := by
  induction rows with
  | nil => simp [total, C.zero_eff]
  | cons r rs ih => simp [total, C.sum_eff, ih]

lemma eff_of_le (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int) (h : (d : Int) ≤ n) :
    C.eff (Y.shriek n) := by
  rw [shriek_eq]
  exact C.shift_eff _ _ (C.twist_eff _ _ (by omega) Y.effective)

lemma le_of_eff (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (hdeg : C.H00 Y.motive ≃ Int)
    (n : Int) (h : C.eff (Y.shriek n)) : (d : Int) ≤ n := by
  by_contra hlt
  push Not at hlt
  have h1 := C.shift_eff (2 * (d : Int)) _ h
  rw [shriek_eq, C.shift_add, show 2 * (d : Int) + -2 * (d : Int) = 0 by ring, C.shift_zero] at h1
  have h2 := C.negative ((d : Int) - n) _ (by omega) h1
  rw [C.twist_add, show (d : Int) - n + (n - d) = 0 by ring, C.twist_zero] at h2
  have := h2.elim (hdeg.symm 0) (hdeg.symm 1)
  simpa using congrArg hdeg this

def calc0 : Calculus where
  Obj := Int
  shift _ E := E
  twist a E := a + E
  zero := 0
  direct E F := min E F
  eff E := 0 ≤ E
  H00 E := if E = 0 then Int else Unit
  shift_zero _ := rfl
  shift_add _ _ _ := rfl
  twist_zero E := by simp
  twist_add a b E := by show a + (b + E) = (a + b) + E; ring
  commute _ _ _ := rfl
  zero_eff := le_refl _
  sum_eff E F := le_min_iff
  shift_eff _ _ h := h
  twist_eff m E hm hE := by show (0 : Int) ≤ m + E; omega
  negative m E hm hE := by
    show Subsingleton (if m + E = 0 then Int else Unit)
    rw [if_neg (by omega)]
    infer_instance

def piece (d : Nat) : SmoothPiece calc0 d where
  motive := (0 : Int)
  shriek n := (n + -(d : Int) : Int)
  effective := le_refl (0 : Int)
  purity := by show (0 + -(d : Int) : Int) = -(d : Int) + 0; ring
  projection n := by show (n + -(d : Int) : Int) = n + (0 + -(d : Int)); ring

def row (d : Nat) : Row calc0 where
  dim := d
  whole := piece d
  inside := piece d
  degree_zero := Equiv.cast (show (if (0 : Int) = 0 then Int else Unit) = Int from if_pos rfl)

end OMA.P_mo_280693

open OMA.S_mo_280693 OMA.P_mo_280693 in
/-- Unfold purity/projection with twist commuting; effectivity of the total sum is checked row by row,
a negative twist being excluded by H00 ≃ ℤ; an integer-graded toy calculus realises every dimension. -/
theorem OMA.solution : type_of% @OMA.S_mo_280693.main := by
  refine ⟨shriek_eq, fun C rows n => ⟨?_, ?_⟩, ⟨calc0, fun d => ⟨row d, rfl⟩⟩⟩
  · rw [eff_total]
    exact ⟨fun h r hr => le_of_eff C _ r.whole r.degree_zero n (h r hr),
      fun h r hr => eff_of_le C _ r.whole n (h r hr)⟩
  · rw [eff_total, eff_total]
    intro h r hr
    exact eff_of_le C _ r.inside n (le_of_eff C _ r.whole r.degree_zero n (h r hr))
