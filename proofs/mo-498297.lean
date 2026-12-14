import OMAStatements.S_mo_498297
import Mathlib

namespace OMA.P_mo_498297

open OMA.S_mo_498297

theorem dyn_ext {D : DynkinDiagram} (f g : DynkinAut D) (h1 : f.toFun = g.toFun)
    (h2 : f.invFun = g.invFun) : f = g := by
  cases f
  cases g
  dsimp only at h1 h2
  subst h1
  subst h2
  rfl

theorem dyn_ext' {D : DynkinDiagram} (f g : DynkinAut D) (h : f.toFun = g.toFun) : f = g :=
  dyn_ext f g h (funext fun v => by
    have := f.left_inv (g.invFun v)
    rw [h, g.right_inv] at this
    exact this)

theorem satake_ext {S : SatakeDiagram} (f g : SatakeAut S) (h : f.toDynkin = g.toDynkin) :
    f = g := by
  cases f
  cases g
  dsimp only at h
  subst h
  rfl

theorem part1 (S : SatakeDiagram) :
      (∀ f g h : SatakeAut S,
        satakeAutComp (satakeAutComp f g) h = satakeAutComp f (satakeAutComp g h)) ∧
      (∀ f : SatakeAut S,
        satakeAutComp (satakeAutId S) f = f ∧
        satakeAutComp f (satakeAutId S) = f ∧
        satakeAutComp f (satakeAutInv f) = satakeAutId S ∧
        satakeAutComp (satakeAutInv f) f = satakeAutId S) ∧
      (∀ f g : SatakeAut S,
        (satakeAutComp f g).toDynkin = dynkinAutComp f.toDynkin g.toDynkin) ∧
      (∀ f g : SatakeAut S, f.toDynkin = g.toDynkin → f = g) := by
  refine ⟨fun _ _ _ => rfl, fun f => ⟨rfl, rfl, ?_, ?_⟩, fun _ _ => rfl, satake_ext⟩
  · exact satake_ext _ _ (dyn_ext _ _ (funext f.toDynkin.right_inv)
      (funext f.toDynkin.right_inv))
  · exact satake_ext _ _ (dyn_ext _ _ (funext f.toDynkin.left_inv)
      (funext f.toDynkin.left_inv))

/-! ### D4 -/

def C4 (i j : Fin 4) : Int := if i = j then 2 else if i = 0 ∨ j = 0 then -1 else 0

abbrev D4 : DynkinDiagram := ⟨Fin 4, C4⟩

def mk4 (p q : Fin 4 → Fin 4) (h1 : ∀ v, q (p v) = v) (h2 : ∀ v, p (q v) = v)
    (h3 : ∀ u v, C4 (p u) (p v) = C4 u v) : DynkinAut D4 := ⟨p, q, h1, h2, h3⟩

def p2 : Fin 4 → Fin 4 := ![0, 2, 1, 3]
def p3 : Fin 4 → Fin 4 := ![0, 3, 2, 1]
def p4 : Fin 4 → Fin 4 := ![0, 1, 3, 2]
def p5 : Fin 4 → Fin 4 := ![0, 2, 3, 1]
def p6 : Fin 4 → Fin 4 := ![0, 3, 1, 2]

def d1 : DynkinAut D4 := dynkinAutId D4
def d2 : DynkinAut D4 := mk4 p2 p2 (by decide) (by decide) (by decide)
def d3 : DynkinAut D4 := mk4 p3 p3 (by decide) (by decide) (by decide)
def d4 : DynkinAut D4 := mk4 p4 p4 (by decide) (by decide) (by decide)
def d5 : DynkinAut D4 := mk4 p5 p6 (by decide) (by decide) (by decide)
def d6 : DynkinAut D4 := mk4 p6 p5 (by decide) (by decide) (by decide)

def vals (d : DynkinAut D4) : Fin 4 × Fin 4 := (d.toFun (1 : Fin 4), d.toFun (2 : Fin 4))

set_option maxRecDepth 100000 in
theorem key4 : ∀ a b c d : Fin 4,
    (∀ u v : Fin 4, C4 (![a, b, c, d] u) (![a, b, c, d] v) = C4 u v) →
    (a, b, c, d) = ((0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4)) ∨
    (a, b, c, d) = ((0 : Fin 4), (2 : Fin 4), (1 : Fin 4), (3 : Fin 4)) ∨
    (a, b, c, d) = ((0 : Fin 4), (3 : Fin 4), (2 : Fin 4), (1 : Fin 4)) ∨
    (a, b, c, d) = ((0 : Fin 4), (1 : Fin 4), (3 : Fin 4), (2 : Fin 4)) ∨
    (a, b, c, d) = ((0 : Fin 4), (2 : Fin 4), (3 : Fin 4), (1 : Fin 4)) ∨
    (a, b, c, d) = ((0 : Fin 4), (3 : Fin 4), (1 : Fin 4), (2 : Fin 4)) := by
  decide

theorem eq_of_vals4 (d e : DynkinAut D4)
    (h : (d.toFun (0 : Fin 4), d.toFun (1 : Fin 4), d.toFun (2 : Fin 4), d.toFun (3 : Fin 4)) =
      (e.toFun (0 : Fin 4), e.toFun (1 : Fin 4), e.toFun (2 : Fin 4), e.toFun (3 : Fin 4))) :
    d = e := by
  have ht : d.toFun = e.toFun := by
    funext u
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    fin_cases u
    exacts [h0, h1, h2, h3]
  exact dyn_ext' d e ht

theorem classify4 (d : DynkinAut D4) :
    d = d1 ∨ d = d2 ∨ d = d3 ∨ d = d4 ∨ d = d5 ∨ d = d6 := by
  have hk := key4 (d.toFun (0 : Fin 4)) (d.toFun (1 : Fin 4)) (d.toFun (2 : Fin 4))
    (d.toFun (3 : Fin 4)) (by
      intro u v
      have hu : ∀ w : Fin 4, ![d.toFun (0 : Fin 4), d.toFun (1 : Fin 4), d.toFun (2 : Fin 4),
          d.toFun (3 : Fin 4)] w = d.toFun w := by
        intro w
        fin_cases w <;> rfl
      rw [hu, hu]
      exact d.map_cartan u v)
  rcases hk with h | h | h | h | h | h
  · exact Or.inl (eq_of_vals4 d d1 h)
  · exact Or.inr (Or.inl (eq_of_vals4 d d2 h))
  · exact Or.inr (Or.inr (Or.inl (eq_of_vals4 d d3 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of_vals4 d d4 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of_vals4 d d5 h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of_vals4 d d6 h)))))

abbrev SD4 : SatakeDiagram where
  dynkin := D4
  isBlack := fun v => decide (v = (3 : Fin 4))
  tau := fun v => v
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ _ => rfl

theorem p2_black : ∀ v : Fin 4, decide (p2 v = (3 : Fin 4)) = decide (v = (3 : Fin 4)) := by
  decide

def t1 : SatakeAut SD4 := satakeAutId SD4

def t2 : SatakeAut SD4 where
  toDynkin := d2
  map_black := p2_black
  comm_tau := fun _ => rfl

def valS (s : SatakeAut SD4) : Fin 4 := s.toDynkin.toFun (1 : Fin 4)

theorem p3_3 : p3 3 ≠ 3 := by decide
theorem p4_3 : p4 3 ≠ 3 := by decide
theorem p5_3 : p5 3 ≠ 3 := by decide
theorem p6_3 : p6 3 ≠ 3 := by decide

theorem classifyS4 (s : SatakeAut SD4) : s = t1 ∨ s = t2 := by
  have h3 : s.toDynkin.toFun (3 : Fin 4) = (3 : Fin 4) :=
    of_decide_eq_true (s.map_black (3 : Fin 4))
  rcases classify4 s.toDynkin with h | h | h | h | h | h
  · exact Or.inl (satake_ext _ _ h)
  · exact Or.inr (satake_ext _ _ h)
  · rw [h] at h3
    exact absurd h3 p3_3
  · rw [h] at h3
    exact absurd h3 p4_3
  · rw [h] at h3
    exact absurd h3 p5_3
  · rw [h] at h3
    exact absurd h3 p6_3

/-! ### A3 -/

def C3 (i j : Fin 3) : Int :=
  if i = j then 2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0

abbrev A3 : DynkinDiagram := ⟨Fin 3, C3⟩

def q : Fin 3 → Fin 3 := ![2, 1, 0]

theorem q_invol : ∀ v : Fin 3, q (q v) = v := by decide
theorem q_cartan : ∀ u v : Fin 3, C3 (q u) (q v) = C3 u v := by decide
theorem q_ne : q 0 ≠ 0 := by decide

def e2 : DynkinAut A3 := ⟨q, q, q_invol, q_invol, q_cartan⟩

theorem key3 : ∀ a b c : Fin 3,
    (∀ u v : Fin 3, C3 (![a, b, c] u) (![a, b, c] v) = C3 u v) →
    (a, b, c) = ((0 : Fin 3), (1 : Fin 3), (2 : Fin 3)) ∨
    (a, b, c) = ((2 : Fin 3), (1 : Fin 3), (0 : Fin 3)) := by
  decide

theorem eq_of_vals3 (d e : DynkinAut A3)
    (h : (d.toFun (0 : Fin 3), d.toFun (1 : Fin 3), d.toFun (2 : Fin 3)) =
      (e.toFun (0 : Fin 3), e.toFun (1 : Fin 3), e.toFun (2 : Fin 3))) :
    d = e := by
  have ht : d.toFun = e.toFun := by
    funext u
    simp only [Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2⟩ := h
    fin_cases u
    exacts [h0, h1, h2]
  exact dyn_ext' d e ht

theorem classify3 (d : DynkinAut A3) : d = dynkinAutId A3 ∨ d = e2 := by
  have hk := key3 (d.toFun (0 : Fin 3)) (d.toFun (1 : Fin 3)) (d.toFun (2 : Fin 3)) (by
      intro u v
      have hu : ∀ w : Fin 3, ![d.toFun (0 : Fin 3), d.toFun (1 : Fin 3),
          d.toFun (2 : Fin 3)] w = d.toFun w := by
        intro w
        fin_cases w <;> rfl
      rw [hu, hu]
      exact d.map_cartan u v)
  rcases hk with h | h
  · exact Or.inl (eq_of_vals3 d (dynkinAutId A3) h)
  · exact Or.inr (eq_of_vals3 d e2 h)

abbrev SA3 : SatakeDiagram where
  dynkin := A3
  isBlack := fun _ => false
  tau := q
  tau_invol := q_invol
  tau_cartan := q_cartan
  tau_black := fun _ h => Bool.noConfusion h

def u2 : SatakeAut SA3 where
  toDynkin := e2
  map_black := fun _ => rfl
  comm_tau := fun _ => rfl

def valS3 (s : SatakeAut SA3) : Fin 3 := s.toDynkin.toFun (0 : Fin 3)

/-! ### A1 -/

abbrev SA1 : SatakeDiagram where
  dynkin := ⟨Unit, fun _ _ => 2⟩
  isBlack := fun _ => false
  tau := fun v => v
  tau_invol := fun _ => rfl
  tau_cartan := fun _ _ => rfl
  tau_black := fun _ _ => rfl

/-! ### real-like rings -/

def intR : RealLikeRing where
  carrier := Int
  zero := 0
  one := 1
  add := fun (x y : Int) => x + y
  neg := fun (x : Int) => -x
  mul := fun (x y : Int) => x * y
  add_comm := fun (x y : Int) => add_comm x y
  add_assoc := fun (x y z : Int) => add_assoc x y z
  zero_add := fun (x : Int) => zero_add x
  add_neg_cancel := fun (x : Int) => add_neg_cancel x
  mul_comm := fun (x y : Int) => mul_comm x y
  mul_assoc := fun (x y z : Int) => mul_assoc x y z
  one_mul := fun (x : Int) => one_mul x
  left_distrib := fun (x y z : Int) => mul_add x y z
  two_ne_zero := by decide
  sq_ne_neg_one := fun (a : Int) h => by
    have h' : a * a = -1 := h
    nlinarith [mul_self_nonneg a]

abbrev toCR (R : RealLikeRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg_cancel a)) R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

theorem outer_add (R : RealLikeRing) (x y : Sl2 R) :
    sl2Outer R (sl2Add R x y) = sl2Add R (sl2Outer R x) (sl2Outer R y) := by
  let _ := toCR R
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show -(x.2.1 + y.2.1) = -x.2.1 + -y.2.1
    ring
  · show -(x.2.2 + y.2.2) = -x.2.2 + -y.2.2
    ring

theorem outer_bracket (R : RealLikeRing) (x y : Sl2 R) :
    sl2Outer R (sl2Bracket R x y) = sl2Bracket R (sl2Outer R x) (sl2Outer R y) := by
  let _ := toCR R
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x.2.1 * y.2.2 + -(x.2.2 * y.2.1) = (-x.2.1) * (-y.2.2) + -((-x.2.2) * (-y.2.1))
    ring
  · show -((1 + 1) * (x.1 * y.2.1 + -(x.2.1 * y.1))) =
      (1 + 1) * (x.1 * (-y.2.1) + -((-x.2.1) * y.1))
    ring
  · show -((1 + 1) * (x.2.2 * y.1 + -(x.1 * y.2.2))) =
      (1 + 1) * ((-x.2.2) * y.1 + -(x.1 * (-y.2.2)))
    ring

theorem outer_invol (R : RealLikeRing) (x : Sl2 R) : sl2Outer R (sl2Outer R x) = x := by
  let _ := toCR R
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show - -x.2.1 = x.2.1
    ring
  · show - -x.2.2 = x.2.2
    ring

theorem outer_ne (R : RealLikeRing) : ∃ x : Sl2 R, sl2Outer R x ≠ x := by
  let _ := toCR R
  refine ⟨(R.zero, R.one, R.zero), fun h => ?_⟩
  have h2 : (-1 : R.carrier) = 1 := congrArg (fun p => p.2.1) h
  apply R.two_ne_zero
  show (1 : R.carrier) + 1 = 0
  linear_combination (-1 : R.carrier) * h2

theorem ad_ne (R : RealLikeRing) (a b c d : R.carrier) :
    ∃ x : Sl2 R, sl2Ad R a b c d x ≠ sl2Outer R x := by
  let _ := toCR R
  refine ⟨(R.zero, R.one, R.zero), fun h => ?_⟩
  have h2 : (-((1 + 1) * (a * b * 0)) + a * a * 1 + -(b * b * 0) : R.carrier) = -1 :=
    congrArg (fun p => p.2.1) h
  apply R.sq_ne_neg_one a
  show a * a = -1
  linear_combination h2

end OMA.P_mo_498297

open OMA.S_mo_498297 OMA.P_mo_498297 in
theorem OMA.solution : type_of% @OMA.S_mo_498297.main := by
  refine ⟨part1, ⟨SD4, d1, d2, d3, d4, d5, d6, t1, t2, ?_⟩, ⟨SA3, satakeAutId SA3, u2, ?_⟩,
    ⟨SA1, ?_⟩, ⟨intR, ?_⟩, ?_⟩
  · refine ⟨fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      fun h => absurd (congrArg vals h) (by decide),
      classify4, ?_, classifyS4⟩
    exact fun h => absurd (congrArg valS h) (by decide)
  · refine ⟨⟨(0 : Fin 3), q_ne⟩, ?_, ?_⟩
    · exact fun h => absurd (congrArg valS3 h) (by decide)
    · intro s
      rcases classify3 s.toDynkin with h | h
      · exact Or.inl (satake_ext _ _ h)
      · exact Or.inr (satake_ext _ _ h)
  · intro s
    exact satake_ext _ _ (dyn_ext' _ _ (funext fun _ => rfl))
  · show (1 : Int) ≠ 0
    decide
  · intro R
    exact ⟨outer_add R, outer_bracket R, outer_invol R, outer_ne R,
      fun a b c d _ => ad_ne R a b c d⟩
