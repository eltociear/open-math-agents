import OMAStatements.S_mo_397408
import Mathlib

namespace OMA.P_mo_397408
open OMA.S_mo_397408

theorem fix_iff {m : Nat} (y : Apartment m) (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧ g.act y = y) ↔
      ∀ i, 2 ∣ (y i - y (w.invFun i)) := by
  constructor
  · rintro ⟨g, rfl, hg⟩ i
    have := congrFun hg i
    simp only [AffineWeylElem.act, SignedPerm.act] at this
    split_ifs at this with h
    · exact ⟨-y (g.linear.invFun i) + g.shift i, by linarith⟩
    · exact ⟨g.shift i, by linarith⟩
  · intro h
    have h' : ∀ i, 2 ∣ (y i - w.act y i) := by
      intro i
      simp only [SignedPerm.act]
      split_ifs
      · obtain ⟨c, hc⟩ := h i
        exact ⟨c + y (w.invFun i), by linarith⟩
      · exact h i
    refine ⟨⟨fun i => (y i - w.act y i) / 2, w⟩, rfl, ?_⟩
    funext i
    simp only [AffineWeylElem.act]
    rw [Int.mul_ediv_cancel' (h' i)]
    ring

theorem alc_dvd_iff (m : Nat) (t : Fin (m + 1)) (i j : Fin m) :
    2 ∣ (alcoveVertex m t i - alcoveVertex m t j) ↔ (i.val < t.val ↔ j.val < t.val) := by
  by_cases h1 : i.val < t.val <;> by_cases h2 : j.val < t.val <;>
    simp [alcoveVertex, h1, h2]

theorem fix_alc (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m) :
    (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w := by
  rw [fix_iff]
  simp only [alc_dvd_iff, PreservesPrefix]
  constructor
  · intro h j
    have := h (w.toFun j)
    rw [w.left_inv] at this
    exact this
  · intro h i
    have := h (w.invFun i)
    rw [w.right_inv] at this
    exact this

def swapPerm (m : Nat) (a b : Fin m) : SignedPerm m where
  toFun := Equiv.swap a b
  invFun := Equiv.swap a b
  left_inv := fun i => Equiv.swap_apply_self a b i
  right_inv := fun i => Equiv.swap_apply_self a b i
  sign := fun _ => false

theorem full_iff (m : Nat) (t : Fin (m + 1)) :
    HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  unfold HasFullWeylStabilizer
  simp only [fix_alc, PreservesPrefix]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have ht : t.val < m := by omega
    have := (h (swapPerm m ⟨0, by omega⟩ ⟨t.val, ht⟩) ⟨0, by omega⟩)
    simp only [swapPerm, Equiv.swap_apply_left, Fin.val_mk] at this
    omega
  · rintro (h | h) w i
    · simp [h]
    · rw [h]; exact ⟨fun _ => i.2, fun _ => (w.toFun i).2⟩

theorem special_iff (m : Nat) (t : Fin (m + 1)) :
    IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have ht : t.val < m := by omega
    have := (h ⟨0, by omega⟩ ⟨t.val, ht⟩ (by show 0 < t.val; omega)).1
    rw [alc_dvd_iff] at this
    simp only at this
    omega
  · rintro (h | h) i j _
    · simp [alcoveVertex, h]
    · have hi : i.val < t.val := by omega
      have hj : j.val < t.val := by omega
      simp [alcoveVertex, hi, hj]

theorem hyper_iff (m : Nat) (t : Fin (m + 1)) :
    IsHyperspecialVertex m (alcoveVertex m t) ↔ t.val = 0 := by
  constructor
  · rintro ⟨_, h⟩
    by_contra hc
    have := h ⟨0, by omega⟩
    simp only [alcoveVertex] at this
    rw [if_pos (by omega)] at this
    norm_num at this
  · intro h
    refine ⟨(special_iff m t).2 (Or.inl h), fun i => ?_⟩
    simp [alcoveVertex, h]

theorem sumFin_nat (k : Nat) (f : Nat → Int) :
    sumFin k (fun i => f i.val) = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sumFin k (fun i => f i.castSucc.val) + f k = _
    simp only [Fin.val_castSucc, ih, Finset.sum_range_succ]

theorem sum_two (t : Nat) (k : Nat) :
    ∑ i ∈ Finset.range k, (if i < t then (2 : Int) else 0) = 2 * (min k t : Nat) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> push_cast <;> omega

theorem lattice_part (m : Nat) (t : Fin (m + 1)) :
      (stdLattice m t).IsParahoricChain ∧
      quotientDualDim m (stdLattice m t) = 2 * (t.val : Int) ∧
      ((stdLattice m t).IsSelfDual ↔ t.val = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => ?_, ?_, fun i => ?_⟩ <;>
      simp only [stdLattice, LatticeProfile.dual] <;> (try split_ifs) <;> norm_num
  · unfold quotientDualDim
    have : (fun i : Fin m => ((stdLattice m t).posVal i - (stdLattice m t).dual.posVal i) +
        ((stdLattice m t).negVal i - (stdLattice m t).dual.negVal i)) =
        fun i => (fun n : Nat => if n < t.val then (2 : Int) else 0) i.val := by
      funext i
      simp only [stdLattice, LatticeProfile.dual]
      split_ifs <;> norm_num
    rw [this, sumFin_nat m (fun n => if n < t.val then (2 : Int) else 0), sum_two]
    simp only [stdLattice, LatticeProfile.dual]
    have : min m t.val = t.val := by omega
    rw [this]; ring
  · simp only [LatticeProfile.IsSelfDual, stdLattice, LatticeProfile.dual,
      LatticeProfile.mk.injEq, funext_iff]
    constructor
    · rintro ⟨h, _, _⟩
      by_contra hc
      have := h ⟨0, by omega⟩
      simp only at this
      rw [if_pos (by omega)] at this
      norm_num at this
    · intro h
      simp [h]

end OMA.P_mo_397408

open OMA.P_mo_397408 OMA.S_mo_397408 in
/-- Alcove vertices have 0/1 coordinates; stabilizers are characterized by parity, giving explicit swap counterexamples. -/
theorem OMA.solution : type_of% @OMA.S_mo_397408.main := by
  refine ⟨fun m t => ⟨special_iff m t, full_iff m t⟩, hyper_iff, fix_alc, ?_, lattice_part, ?_, ?_⟩
  · intro m t h1 h2
    rw [special_iff, full_iff]
    omega
  · intro m t z
    rw [← full_iff]
    unfold HasFullWeylStabilizerGU HasFullWeylStabilizer
    simp only [AffineWeylElem.actGU, Prod.ext_iff, and_true]
  · intro m vc vdet h
    push_cast at h
    exact ⟨vdet - m * vc, by linarith⟩
