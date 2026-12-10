import OMAStatements.S_mo_410792
import Mathlib

namespace OMA.Sol410792

open OMA.S_mo_410792

/-! The group Hopf algebra of the group of order two, with basis `1, s`. -/

abbrev Z2 : HopfAlg where
  H := ℤ × ℤ
  zero := (0, 0)
  one := (1, 0)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (-x.1, -x.2)
  mul := fun x y => (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  add_assoc := fun a b c => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  add_comm := fun a b => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  zero_add := fun a => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  add_neg := fun a => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  mul_assoc := fun a b c => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  one_mul := fun a => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  mul_one := fun a => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  left_distrib := fun a b c => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  right_distrib := fun a b c => Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  T := ℤ × ℤ × ℤ × ℤ
  tZero := (0, 0, 0, 0)
  tAdd := fun t u => (t.1 + u.1, t.2.1 + u.2.1, t.2.2.1 + u.2.2.1, t.2.2.2 + u.2.2.2)
  tNeg := fun t => (-t.1, -t.2.1, -t.2.2.1, -t.2.2.2)
  tMul := fun t u =>
    (t.1 * u.1 + t.2.1 * u.2.1 + t.2.2.1 * u.2.2.1 + t.2.2.2 * u.2.2.2,
     t.1 * u.2.1 + t.2.1 * u.1 + t.2.2.1 * u.2.2.2 + t.2.2.2 * u.2.2.1,
     t.1 * u.2.2.1 + t.2.2.1 * u.1 + t.2.1 * u.2.2.2 + t.2.2.2 * u.2.1,
     t.1 * u.2.2.2 + t.2.2.2 * u.1 + t.2.1 * u.2.2.1 + t.2.2.1 * u.2.1)
  pure := fun x y => (x.1 * y.1, x.1 * y.2, x.2 * y.1, x.2 * y.2)
  tAdd_assoc := fun u v w => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  tAdd_comm := fun u v => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  tZero_add := fun u => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  tAdd_neg := fun u => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  tLeft_distrib := fun u v w => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  tRight_distrib := fun u v w => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_mul := fun a b c d => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_add_left := fun a b c => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_add_right := fun a b c => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_neg_left := fun a b => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_neg_right := fun a b => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_zero_left := fun b => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  pure_zero_right := fun a => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  coprod := fun x => (x.1, 0, 0, x.2)
  counit := fun x => x.1 + x.2
  antipode := fun x => x
  coprod_add := fun a b => Prod.ext (by dsimp only) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only)))
  coprod_neg := fun a => Prod.ext (by dsimp only) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only)))
  coprod_zero := rfl
  coprod_one := Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  coprod_mul := fun a b => Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring)))
  counit_add := fun a b => by dsimp only; ring
  counit_neg := fun a => by dsimp only; ring
  counit_zero := rfl
  counit_one := rfl
  counit_mul := fun a b => by dsimp only; ring
  antipode_one := rfl
  antipode_prim_law := by
    intro x h _
    have h1 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.1) h
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.2.1) h
    dsimp only at h1 h2
    have hx1 : x.1 = 0 := by omega
    have hx2 : x.2 = 0 := by omega
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  antipode_group_law := by
    intro g h hc
    have h1 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.1) h
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.2.1) h
    have h3 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.2.2.1) h
    have h4 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.2.2.2) h
    dsimp only at h1 h2 h3 h4 hc
    have e : (g.1 * g.1 + g.2 * g.2, g.1 * g.2 + g.2 * g.1) = ((1 : ℤ), (0 : ℤ)) :=
      Prod.ext (by dsimp only; linarith) (by dsimp only; linarith)
    exact ⟨e, e⟩

theorem partE1 : ∃ (A : HopfAlg) (g₁ g₂ x : A.H),
    IsGrouplike A g₁ ∧ IsGrouplike A g₂ ∧ g₁ ≠ g₂ ∧ A.counit x = 0 ∧ ¬ IsPrimitive A x := by
  refine ⟨Z2, ((1, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ), ((1, -1) : ℤ × ℤ), ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · intro h
    exact absurd (congrArg Prod.fst h) (by decide)
  · decide
  · intro h
    have h1 := congrArg (fun t : ℤ × ℤ × ℤ × ℤ => t.1) h.1
    dsimp only at h1
    omega

/-! Instances for the abstract part. -/

instance instAddH (A : HopfAlg) : Add A.H := ⟨A.add⟩
instance instMulH (A : HopfAlg) : Mul A.H := ⟨A.mul⟩
instance instNegH (A : HopfAlg) : Neg A.H := ⟨A.neg⟩
instance instZeroH (A : HopfAlg) : Zero A.H := ⟨A.zero⟩
instance instOneH (A : HopfAlg) : One A.H := ⟨A.one⟩

instance instRingH (A : HopfAlg) : Ring A.H :=
  Ring.ofMinimalAxioms A.add_assoc A.zero_add
    (fun a => (A.add_comm _ _).trans (A.add_neg a))
    A.mul_assoc A.one_mul A.mul_one A.left_distrib A.right_distrib

instance instAddT (A : HopfAlg) : Add A.T := ⟨A.tAdd⟩
instance instNegT (A : HopfAlg) : Neg A.T := ⟨A.tNeg⟩
instance instZeroT (A : HopfAlg) : Zero A.T := ⟨A.tZero⟩

instance instGroupT (A : HopfAlg) : AddCommGroup A.T :=
  { AddGroup.ofLeftAxioms A.tAdd_assoc A.tZero_add
      (fun u => (A.tAdd_comm _ _).trans (A.tAdd_neg u)) with
    add_comm := A.tAdd_comm }

theorem hadd (A : HopfAlg) (x y : A.H) : A.add x y = x + y := rfl
theorem hmul (A : HopfAlg) (x y : A.H) : A.mul x y = x * y := rfl
theorem hneg (A : HopfAlg) (x : A.H) : A.neg x = -x := rfl
theorem hzero (A : HopfAlg) : A.zero = (0 : A.H) := rfl
theorem tadd (A : HopfAlg) (u v : A.T) : A.tAdd u v = u + v := rfl
theorem tneg (A : HopfAlg) (u : A.T) : A.tNeg u = -u := rfl
theorem tzero (A : HopfAlg) : A.tZero = (0 : A.T) := rfl

theorem prim_zero (A : HopfAlg) : IsPrimitive A A.zero := by
  refine ⟨?_, A.counit_zero⟩
  rw [A.coprod_zero, A.pure_zero_left, A.pure_zero_right, A.tZero_add]

theorem prim_add (A : HopfAlg) (x y : A.H) (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    IsPrimitive A (A.add x y) := by
  refine ⟨?_, ?_⟩
  · rw [A.coprod_add, hx.1, hy.1, A.pure_add_left, A.pure_add_right]
    simp only [tadd]
    abel
  · rw [A.counit_add, hx.2, hy.2]
    rfl

theorem prim_neg (A : HopfAlg) (x : A.H) (hx : IsPrimitive A x) : IsPrimitive A (A.neg x) := by
  refine ⟨?_, ?_⟩
  · rw [A.coprod_neg, hx.1, A.pure_neg_left, A.pure_neg_right]
    simp only [tadd, tneg]
    abel
  · rw [A.counit_neg, hx.2]
    rfl

theorem prim_bracket (A : HopfAlg) (x y : A.H) (hx : IsPrimitive A x) (hy : IsPrimitive A y) :
    IsPrimitive A (A.bracket x y) := by
  refine ⟨?_, ?_⟩
  · simp only [HopfAlg.bracket, A.coprod_add, A.coprod_neg, A.coprod_mul, hx.1, hy.1,
      A.tLeft_distrib, A.tRight_distrib, A.pure_mul, A.pure_add_left, A.pure_add_right,
      A.pure_neg_left, A.pure_neg_right, A.mul_one, A.one_mul]
    simp only [tadd, tneg]
    abel
  · simp only [HopfAlg.bracket, A.counit_add, A.counit_neg, A.counit_mul, hx.2, hy.2]
    norm_num

theorem antipode_prim (A : HopfAlg) (x : A.H) (hx : IsPrimitive A x) :
    A.antipode x = A.neg x := by
  have h := A.antipode_prim_law x hx.1 hx.2
  rw [A.mul_one, A.antipode_one, A.one_mul] at h
  simp only [hadd, hzero, hneg] at h ⊢
  exact eq_neg_of_add_eq_zero_left h

theorem jacobi (A : HopfAlg) (x y z : A.H) :
    A.add (A.add (A.bracket x (A.bracket y z)) (A.bracket y (A.bracket z x)))
      (A.bracket z (A.bracket x y)) = A.zero := by
  simp only [HopfAlg.bracket, hadd, hmul, hneg, hzero]
  noncomm_ring

theorem group_mul (A : HopfAlg) (g h : A.H) (hg : IsGrouplike A g) (hh : IsGrouplike A h) :
    IsGrouplike A (A.mul g h) := by
  refine ⟨?_, ?_⟩
  · rw [A.coprod_mul, hg.1, hh.1, A.pure_mul]
  · rw [A.counit_mul, hg.2, hh.2]
    rfl

theorem hom_part (A B : HopfAlg) (f : HopfHom A B) :
    (∀ x : A.H, IsPrimitive A x → IsPrimitive B (f.toFun x)) ∧
    (∀ x y : A.H, f.toFun (A.bracket x y) = B.bracket (f.toFun x) (f.toFun y)) ∧
    (∀ g : A.H, IsGrouplike A g → IsGrouplike B (f.toFun g)) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun x y => ?_, fun g hg => ⟨?_, ?_⟩⟩
  · rw [f.map_coprod, hx.1, f.map_tAdd, f.map_pure, f.map_pure, f.map_one]
  · rw [f.map_counit]
    exact hx.2
  · simp only [HopfAlg.bracket]
    rw [f.map_add, f.map_neg, f.map_mul, f.map_mul]
  · rw [f.map_coprod, hg.1, f.map_pure]
  · rw [f.map_counit]
    exact hg.2

/-! Divided power series. -/

theorem primDP_zero (c : ℤ) : primDP c 0 = 0 := rfl
theorem primDP_one (c : ℤ) : primDP c 1 = c := rfl
theorem primDP_add_two (c : ℤ) (n : ℕ) : primDP c (n + 2) = 0 := rfl
theorem oneDP_zero : oneDP 0 = 1 := rfl
theorem oneDP_succ (n : ℕ) : oneDP (n + 1) = 0 := rfl
theorem oneDP_one : oneDP 1 = 0 := rfl

theorem isPrim_primDP (c : ℤ) : IsPrimDP (primDP c) := by
  refine ⟨?_, rfl⟩
  intro i j
  unfold coprodDP
  match i, j with
  | 0, j =>
    rw [Nat.zero_add, primDP_zero, oneDP_zero]
    ring
  | 1, 0 =>
    rw [primDP_one, primDP_zero, oneDP_zero, oneDP_one]
    ring
  | 1, j + 1 =>
    have e : 1 + (j + 1) = j + 2 := by omega
    rw [e, primDP_add_two, oneDP_succ, oneDP_one]
    ring
  | i + 2, j =>
    have e : i + 2 + j = (i + j) + 2 := by omega
    have e2 : oneDP (i + 2) = 0 := rfl
    rw [e, primDP_add_two, primDP_add_two, e2]
    ring

theorem prim_iff (p : DPSeries) : IsPrimDP p ↔ p = primDP (p 1) := by
  constructor
  · rintro ⟨h, h0⟩
    funext n
    match n with
    | 0 => exact h0
    | 1 => rfl
    | n + 2 =>
      have h1 := h (n + 1) 1
      simp only [coprodDP, oneDP_succ, mul_zero, zero_mul, add_zero] at h1
      rw [primDP_add_two]
      exact h1
  · intro h
    rw [h]
    exact isPrim_primDP _

theorem isGroup_expDP (c : ℤ) : IsGroupDP (expDP c) :=
  ⟨fun i j => pow_add c i j, pow_zero c⟩

theorem group_iff (g : DPSeries) : IsGroupDP g ↔ g = expDP (g 1) := by
  constructor
  · rintro ⟨h, h0⟩
    funext n
    induction n with
    | zero =>
      change g 0 = (g 1) ^ 0
      rw [pow_zero]
      exact h0
    | succ m ih =>
      have ih' : g m = (g 1) ^ m := ih
      have h1 : g (m + 1) = g m * g 1 := h m 1
      change g (m + 1) = (g 1) ^ (m + 1)
      rw [pow_succ, ← ih']
      exact h1
  · intro h
    rw [h]
    exact isGroup_expDP _

theorem natChoose_eq : ∀ n k : ℕ, natChoose n k = Nat.choose n k
  | 0, 0 => rfl
  | n + 1, 0 => rfl
  | 0, k + 1 => rfl
  | n + 1, k + 1 => by
    rw [natChoose, natChoose_eq n k, natChoose_eq n (k + 1), Nat.choose_succ_succ]

theorem sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ k ∈ Finset.range (n + 1), f k := by
  induction n with
  | zero => simp [sumTo]
  | succ m ih => rw [sumTo, ih, Finset.sum_range_succ _ (m + 1)]

theorem mul_exp (c d : ℤ) : mulDP (expDP c) (expDP d) = expDP (c + d) := by
  funext n
  simp only [mulDP, expDP]
  rw [sumTo_eq, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  rw [natChoose_eq]
  ring

theorem antipode_exp (c : ℤ) : antipodeDP (expDP c) = expDP (-c) := by
  funext n
  simp only [antipodeDP, expDP]
  rw [← mul_pow, neg_one_mul]

theorem exp_zero : expDP 0 = oneDP := by
  funext n
  cases n with
  | zero => rfl
  | succ m =>
    change (0 : ℤ) ^ (m + 1) = 0
    exact zero_pow (Nat.succ_ne_zero m)

theorem mul_antipode (c : ℤ) : mulDP (expDP c) (antipodeDP (expDP c)) = oneDP := by
  rw [antipode_exp, mul_exp, add_neg_cancel, exp_zero]

theorem log_exp (c : ℤ) : logDP (expDP c) = primDP c := by
  unfold logDP
  have h : expDP c 1 = c := pow_one c
  rw [h]

end OMA.Sol410792

open OMA.S_mo_410792 OMA.Sol410792 in
theorem OMA.solution : type_of% @OMA.S_mo_410792.main := by
  refine ⟨⟨fun A => ⟨prim_zero A, prim_add A, prim_neg A, prim_bracket A, antipode_prim A,
      jacobi A⟩,
    fun A => ⟨⟨A.coprod_one, A.counit_one⟩, group_mul A,
      fun g hg => A.antipode_group_law g hg.1 hg.2⟩,
    hom_part⟩,
    ⟨prim_iff, group_iff, fun c => ⟨isPrim_primDP c, isGroup_expDP c⟩, mul_exp, antipode_exp,
      mul_antipode, log_exp⟩,
    ⟨partE1, isPrim_primDP 1, rfl, ?_, isGroup_expDP 2, ?_, ?_, ?_⟩⟩
  · intro h
    have h0 : (0 : ℤ) = 1 := h.2
    omega
  · change (2 : ℤ) ^ 2 = 4
    norm_num
  · intro h
    have h0 : (2 : ℤ) ^ 0 = 0 := h.2
    norm_num at h0
  · rw [mul_exp]
    norm_num
