import OMAStatements.S_mo_388968
import Mathlib

namespace Pre0Mo388968
open OMA.S_mo_388968

theorem part1 (M : C4ModF2) (p : Nat) (v : M.ty) :
    c4Diff M (p + 1) (c4Diff M p v) = M.zero := by
  have : Std.Associative M.add := ⟨M.add_assoc⟩
  have : Std.Commutative M.add := ⟨M.add_comm⟩
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · unfold c4Diff
    rw [if_neg (show ¬ (p + 1) % 2 = 0 by omega), if_pos h]
    simp only [M.act_add, M.act_pow4]
    generalize M.act (M.act (M.act v)) = d
    generalize M.act (M.act v) = c
    generalize M.act v = b
    trans M.add (M.add (M.add v b) (M.add c d)) (M.add (M.add v b) (M.add c d))
    · ac_rfl
    · exact M.add_self _
  · unfold c4Diff
    rw [if_pos (show (p + 1) % 2 = 0 by omega), if_neg (show ¬ p % 2 = 0 by omega)]
    simp only [M.act_add, M.act_pow4]
    generalize M.act (M.act (M.act v)) = d
    generalize M.act (M.act v) = c
    generalize M.act v = b
    trans M.add (M.add (M.add v b) (M.add c d)) (M.add (M.add v b) (M.add c d))
    · ac_rfl
    · exact M.add_self _

theorem triv_diff (p : Nat) (v : Bool) : c4Diff trivF2 p v = trivF2.zero := by
  unfold c4Diff
  split <;> cases v <;> rfl

theorem part2 (p : Nat) : ∃ rep : Bool → C4Cocycle trivF2 p,
      (∀ x : C4Cocycle trivF2 p, ∃ b : Bool, C4CohEq trivF2 p x (rep b)) ∧
      (∀ a b : Bool, C4CohEq trivF2 p (rep a) (rep b) ↔ a = b) := by
  refine ⟨fun b => ⟨b, triv_diff p b⟩, ?_, ?_⟩
  · intro x
    refine ⟨x.val, ?_⟩
    cases p with
    | zero => exact rfl
    | succ q =>
      show ∃ u : Bool, trivF2.add x.val x.val = c4Diff trivF2 q u
      exact ⟨false, by rw [triv_diff]; exact trivF2.add_self _⟩
  · intro a b
    cases p with
    | zero => exact Iff.rfl
    | succ q =>
      show (∃ u : Bool, xor a b = c4Diff trivF2 q u) ↔ a = b
      simp only [triv_diff]
      show (∃ u : Bool, xor a b = false) ↔ a = b
      revert a b
      decide

theorem ind_even (q : Nat) (h : q % 2 = 0) (u : Bool × Bool) :
    c4Diff indM1 q u = ((xor u.2 u.1, xor u.1 u.2) : Bool × Bool) := by
  unfold c4Diff
  rw [if_pos h]
  rfl

theorem ind_odd (q : Nat) (h : q % 2 = 1) (u : Bool × Bool) :
    c4Diff indM1 q u = ((false, false) : Bool × Bool) := by
  unfold c4Diff
  rw [if_neg (by omega)]
  rcases u with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem part3 (p : Nat) : ∃ (inv : C4Cocycle indM1 p → Bool) (sec : Bool → C4Cocycle indM1 p),
      (∀ b : Bool, inv (sec b) = b) ∧
      (∀ x y : C4Cocycle indM1 p, C4CohEq indM1 p x y ↔ inv x = inv y) := by
  cases p with
  | zero =>
    refine ⟨fun x => x.val.1, fun b => ⟨(b, b), by cases b <;> rfl⟩, fun b => rfl, ?_⟩
    rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨c, d⟩, hy⟩
    have hx' : ((xor b a, xor a b) : Bool × Bool) = (false, false) := by
      rw [← ind_even 0 rfl (a, b)]; exact hx
    have hy' : ((xor d c, xor c d) : Bool × Bool) = (false, false) := by
      rw [← ind_even 0 rfl (c, d)]; exact hy
    show (((a, b) : Bool × Bool) = (c, d)) ↔ a = c
    clear hx hy
    revert hx' hy'
    revert a b c d
    decide
  | succ q =>
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · refine ⟨fun x => xor x.val.1 x.val.2,
        fun b => ⟨(b, false), ind_odd (q + 1) (by omega) _⟩, fun b => by cases b <;> rfl, ?_⟩
      rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨c, d⟩, hy⟩
      show (∃ u : Bool × Bool, ((xor a c, xor b d) : Bool × Bool) = c4Diff indM1 q u) ↔
        xor a b = xor c d
      simp only [ind_even q h]
      clear hx hy
      revert a b c d
      decide
    · refine ⟨fun x => x.val.1,
        fun b => ⟨(b, b), by rw [ind_even (q + 1) (by omega)]; cases b <;> rfl⟩,
        fun b => rfl, ?_⟩
      rintro ⟨⟨a, b⟩, hx⟩ ⟨⟨c, d⟩, hy⟩
      have hx' : ((xor b a, xor a b) : Bool × Bool) = (false, false) := by
        rw [← ind_even (q + 1) (by omega) (a, b)]; exact hx
      have hy' : ((xor d c, xor c d) : Bool × Bool) = (false, false) := by
        rw [← ind_even (q + 1) (by omega) (c, d)]; exact hy
      show (∃ u : Bool × Bool, ((xor a c, xor b d) : Bool × Bool) = c4Diff indM1 q u) ↔ a = c
      simp only [ind_odd q h]
      clear hx hy
      revert hx' hy'
      revert a b c d
      decide

theorem sum_diff (M N : C4ModF2) (p : Nat) (v : M.ty × N.ty) :
    c4Diff (c4Sum M N) p v = (c4Diff M p v.1, c4Diff N p v.2) := by
  unfold c4Diff
  split <;> rfl

theorem part4 (M N : C4ModF2) (p : Nat) (x y : C4Cocycle (c4Sum M N) p) :
      ∃ (x₁ y₁ : C4Cocycle M p) (x₂ y₂ : C4Cocycle N p),
        x₁.val = x.val.1 ∧ y₁.val = y.val.1 ∧ x₂.val = x.val.2 ∧ y₂.val = y.val.2 ∧
        (C4CohEq (c4Sum M N) p x y ↔ C4CohEq M p x₁ y₁ ∧ C4CohEq N p x₂ y₂) := by
  have hx : (c4Diff M p x.val.1, c4Diff N p x.val.2) = (M.zero, N.zero) :=
    (sum_diff M N p x.val).symm.trans x.property
  have hy : (c4Diff M p y.val.1, c4Diff N p y.val.2) = (M.zero, N.zero) :=
    (sum_diff M N p y.val).symm.trans y.property
  refine ⟨⟨x.val.1, congrArg Prod.fst hx⟩, ⟨y.val.1, congrArg Prod.fst hy⟩,
    ⟨x.val.2, congrArg Prod.snd hx⟩, ⟨y.val.2, congrArg Prod.snd hy⟩, rfl, rfl, rfl, rfl, ?_⟩
  cases p with
  | zero =>
    show x.val = y.val ↔ x.val.1 = y.val.1 ∧ x.val.2 = y.val.2
    exact Prod.ext_iff
  | succ q =>
    show (∃ u : M.ty × N.ty, (M.add x.val.1 y.val.1, N.add x.val.2 y.val.2) =
        c4Diff (c4Sum M N) q u) ↔
      (∃ u, M.add x.val.1 y.val.1 = c4Diff M q u) ∧ (∃ u, N.add x.val.2 y.val.2 = c4Diff N q u)
    constructor
    · rintro ⟨u, hu⟩
      rw [sum_diff] at hu
      exact ⟨⟨u.1, congrArg Prod.fst hu⟩, ⟨u.2, congrArg Prod.snd hu⟩⟩
    · rintro ⟨⟨u1, h1⟩, ⟨u2, h2⟩⟩
      exact ⟨(u1, u2), by rw [sum_diff]; exact Prod.ext h1 h2⟩

end Pre0Mo388968

theorem OMA.solution : type_of% @OMA.S_mo_388968.main := by
  refine ⟨Pre0Mo388968.part1, Pre0Mo388968.part2, Pre0Mo388968.part3, Pre0Mo388968.part4, ?_⟩
  refine ⟨fun x => (x, x), fun y => xor y.1 y.2, fun x => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  · intro x y h
    exact congrArg Prod.fst h
  · intro x
    cases x <;> rfl
  · rintro ⟨a, b⟩
    show xor a b = false → ∃ x : Bool, ((x, x) : Bool × Bool) = (a, b)
    revert a b
    decide
  · intro z
    exact ⟨(z, false), by cases z <;> rfl⟩
  · intro k
    rw [Pre0Mo388968.ind_even (2 * k) (by omega)]
    refine ⟨rfl, ?_⟩
    show ((true, true) : Bool × Bool) ≠ (false, false)
    decide
  · intro k
    rw [Pre0Mo388968.ind_odd (2 * k + 1) (by omega)]
