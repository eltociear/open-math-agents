import OMAStatements.S_mo_390387
import Mathlib

namespace OMA.P_mo_390387
open OMA.S_mo_390387

theorem shift_val {n : ℕ} (i : Fin (n + 1)) :
    (cycShift i).val = if i.val = n then 0 else i.val + 1 := by
  simp only [cycShift]
  have := i.isLt
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem coface_val {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (coface j i).val = if i.val < j.val then i.val else i.val + 1 := by
  unfold coface; split_ifs <;> rfl

theorem codeg_val {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2)) :
    (codeg j i).val = if i.val ≤ j.val then i.val else i.val - 1 := by
  unfold codeg; split_ifs <;> rfl

theorem refl_val {n : ℕ} (i : Fin (n + 1)) : (reflOp i).val = n - i.val := rfl

theorem orderSym_eq (n : ℕ) : orderSym n = (n + 1).factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orderSym, ih, Nat.factorial_succ (n + 1)]

end OMA.P_mo_390387

open OMA.S_mo_390387 OMA.P_mo_390387 in
/-- Fin-index identities by unfolding to values and case analysis with omega; Zappa-Szep associativity by rewriting with the matched-pair axioms; order divisibilities via factorials. -/
theorem OMA.solution : type_of% @OMA.S_mo_390387.main := by
  refine ⟨fun n a b i => ⟨?_, ?_, ?_, fun j => ?_, ?_⟩, fun n i => ⟨?_, ?_, fun j => ?_, fun j k => ?_⟩,
    ?_, fun n => ⟨?_, ?_, ?_, ?_⟩⟩
  · apply Fin.ext
    simp only [cycIter, cycShift]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  · apply Fin.ext
    simp only [cycIter]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm b a]
  · apply Fin.ext
    simp only [cycIter]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    simp only [shift_val, coface_val]
    repeat' split
    all_goals omega
  · apply Fin.ext
    have hi := i.isLt
    simp only [shift_val, coface_val]
    repeat' split
    all_goals omega
  · apply Fin.ext; simp only [refl_val]; have := i.isLt; omega
  · apply Fin.ext
    have hi := i.isLt
    simp only [refl_val, shift_val]
    repeat' split
    all_goals omega
  · apply Fin.ext
    have hi := i.isLt; have hj := j.isLt
    simp only [refl_val, coface_val]
    by_cases h1 : i.val < j.val <;> by_cases h2 : n - i.val < n + 1 - j.val <;>
      simp only [h1, h2, if_true, if_false] <;> omega
  · apply Fin.ext
    have hj := j.isLt; have hk := k.isLt
    simp only [refl_val, codeg_val]
    by_cases h1 : k.val ≤ j.val <;> by_cases h2 : n + 1 - k.val ≤ n - j.val <;>
      simp only [h1, h2, if_true, if_false] <;> omega
  · intro S G mulS eS mulG eG actS actG aS idS aG idG h1 h2 h3 h4 h5 h6
    refine ⟨fun x y z => ?_, fun x => ⟨?_, ?_⟩⟩
    · obtain ⟨s1, g1⟩ := x; obtain ⟨s2, g2⟩ := y; obtain ⟨s3, g3⟩ := z
      simp only [zsMul, Prod.mk.injEq]
      rw [h1, h2, h3, h4, aS, aG]
      exact ⟨rfl, rfl⟩
    · obtain ⟨s, g⟩ := x
      simp only [zsMul, (h5 s).1, (h5 s).2, (idS _).1, (idG _).1]
    · obtain ⟨s, g⟩ := x
      simp only [zsMul, (h6 g).1, (h6 g).2, (idS _).2, (idG _).2]
  · simp [orderDihedral, orderCyclic]
  · rw [orderSym_eq, orderCyclic]; exact Nat.dvd_factorial (by omega) le_rfl
  · exact Dvd.intro_left _ rfl
  · rw [orderHyperoct, orderDihedral, orderSym_eq]
    exact Nat.mul_dvd_mul (dvd_pow_self 2 (by omega)) (Nat.dvd_factorial (by omega) le_rfl)
