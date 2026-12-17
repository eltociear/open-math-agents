import OMAStatements.S_mo_431226
import Mathlib.Tactic.Abel

namespace OMA.P_mo_431226
open OMA.S_mo_431226

abbrev inst (A : AbGroup) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  { add_assoc := A.add_assoc
    zero_add := A.zero_add
    add_zero := A.add_zero
    add_comm := A.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => by
      change A.add (A.neg a) a = A.zero
      rw [A.add_comm]; exact A.add_neg a }

theorem l_sub (A : AbGroup) (x y : A.Carrier) : A.add x (A.neg (A.add x (A.neg y))) = y := by
  let _ := inst A
  change x + -(x + -y) = y
  abel

theorem l_add_sub (A : AbGroup) (x y : A.Carrier) : A.add (A.add x (A.neg y)) y = x := by
  let _ := inst A
  change (x + -y) + y = x
  abel

theorem l_negz (A : AbGroup) : A.neg A.zero = A.zero := by
  let _ := inst A
  change -(0 : A.Carrier) = 0
  exact neg_zero

theorem l_negeq (A : AbGroup) (x : A.Carrier) (h : A.zero = A.neg x) : x = A.zero := by
  let _ := inst A
  change (0 : A.Carrier) = -x at h
  change x = 0
  exact neg_eq_zero.mp h.symm

theorem l_nz (A : AbGroup) (k : Nat) : nsmul A k A.zero = A.zero := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [nsmul, ih, A.add_zero]

theorem castz {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (h ▸ x : B.Carrier) = B.zero ↔ x = A.zero := by
  subst h; rfl

def gseq (A : AbGroup) (divK : A.Carrier → A.Carrier) (f : Nat → A.Carrier) (N : Nat) :
    Nat → A.Carrier
  | 0 => A.zero
  | j + 1 => divK (A.add (gseq A divK f N j) (A.neg (f (N - j))))

end OMA.P_mo_431226

open OMA.S_mo_431226 OMA.P_mo_431226 in
/-- Parts 1,3,4 read off the exactness fields; parts 2 and 5 are inductions on the telescope with group algebra via a local AddCommGroup instance. -/
theorem OMA.solution : type_of% @OMA.S_mo_431226.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L H n
    exact ⟨fun x => L.exact_pi0 H n x, fun z => L.exact_piM H n z,
      fun w => (L.exact_pi1 H n w).symm⟩
  · intro A k a h m
    induction m with
    | zero => exact h 0
    | succ m ih =>
      have := h (m + 1)
      change A.add (a (m + 1)) (A.neg (nsmul A k (a m))) = A.zero at this
      rw [ih, l_nz, l_negz, A.add_zero] at this
      exact this
  · intro L H n hinj
    refine ⟨fun z => ?_, fun x => L.exact_pi0 H n x⟩
    apply (L.exact_piM H n z).1
    apply hinj
    exact (L.exact_pi1 H n _).2 ⟨z, rfl⟩
  · intro L H n k h1 h2 hφ hφ2
    refine ⟨fun x => (L.exact_pi0 H n x).trans (exists_congr fun y => by rw [hφ]), fun w => ?_⟩
    rw [← L.exact_pi1 H n w, hφ2, castz]
  · intro A k divK hd1 hd2
    have divz : divK A.zero = A.zero := by
      have := hd2 A.zero
      rw [l_nz] at this
      exact this
    refine ⟨?_, ?_⟩
    · rintro a ⟨c, ⟨N, hN⟩, hc⟩
      have h0 : a = c 0 := by
        have := hc 0
        change a = A.add A.zero (c 0) at this
        rw [A.zero_add] at this
        exact this
      have step : ∀ m, c (m + 1) = A.zero → c m = A.zero := by
        intro m hm
        have := hc (m + 1)
        change A.zero = A.add A.zero (A.add (c (m + 1)) (A.neg (nsmul A k (c m)))) at this
        rw [A.zero_add, hm, A.zero_add] at this
        have h3 := l_negeq A _ this
        rw [← hd2 (c m), h3, divz]
      have all : ∀ j, c (N - j) = A.zero := by
        intro j
        induction j with
        | zero => simpa using hN N le_rfl
        | succ j ih =>
          by_cases hj : j < N
          · apply step
            have e : N - (j + 1) + 1 = N - j := by omega
            rw [e]; exact ih
          · have e : N - (j + 1) = N - j := by omega
            rw [e]; exact ih
      rw [h0]
      simpa using all N
    · rintro f ⟨N, hN⟩
      let c : Nat → A.Carrier := fun m => if m < N then gseq A divK f N (N - m) else A.zero
      have cs : ∀ m, m < N → c (m + 1) = gseq A divK f N (N - m - 1) := by
        intro m hm
        by_cases h : m + 1 < N
        · simp only [c, if_pos h]; congr 1
        · simp only [c, if_neg h]
          have e : N - m - 1 = 0 := by omega
          rw [e]; rfl
      have key : ∀ m, nsmul A k (c m) = A.add (c (m + 1)) (A.neg (f (m + 1))) := by
        intro m
        by_cases hm : m < N
        · rw [cs m hm]
          have e : N - m = (N - m - 1) + 1 := by omega
          simp only [c, if_pos hm]
          rw [e, gseq]
          rw [hd1]
          congr 3; omega
        · have hm1 : ¬ (m + 1 < N) := by omega
          simp only [c, if_neg hm, if_neg hm1]
          rw [hN (m + 1) (by omega), l_nz, l_negz, A.add_zero]
      refine ⟨A.add (f 0) (A.neg (c 0)), ⟨c, ⟨N, fun m hm => ?_⟩, fun m => ?_⟩⟩
      · simp only [c]; rw [if_neg (by omega)]
      · cases m with
        | zero =>
          change f 0 = A.add (A.add (f 0) (A.neg (c 0))) (c 0)
          rw [l_add_sub]
        | succ m =>
          change f (m + 1) = A.add A.zero (A.add (c (m + 1)) (A.neg (nsmul A k (c m))))
          rw [A.zero_add, key, l_sub]
