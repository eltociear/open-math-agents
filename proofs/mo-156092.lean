import OMAStatements.S_mo_156092
import Mathlib.Tactic

namespace OMA.P_mo_156092
open OMA.S_mo_156092

theorem self_add (R : OMA.S_mo_156092.CommRing) (x : R.Carrier) (h : R.add x x = x) :
    x = R.zero := by
  have : R.add (R.add x x) (R.neg x) = R.add x (R.neg x) := by rw [h]
  rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at this
  exact this

theorem mul_zero' (R : OMA.S_mo_156092.CommRing) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply self_add
  rw [← R.left_distrib, R.add_zero]

def toCR (R : OMA.S_mo_156092.CommRing) : _root_.CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  { add_assoc := R.add_assoc
    zero_add := R.zero_add
    add_zero := R.add_zero
    add_comm := R.add_comm
    neg_add_cancel := fun a => by
      show R.add (R.neg a) a = R.zero
      rw [R.add_comm]; exact R.add_neg_cancel a
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := fun a => by
      show R.mul a R.one = a
      rw [R.mul_comm]; exact R.one_mul a
    left_distrib := R.left_distrib
    right_distrib := fun a b c => by
      show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
    zero_mul := fun a => by
      show R.mul R.zero a = R.zero
      rw [R.mul_comm]; exact mul_zero' R a
    mul_zero := mul_zero' R
    mul_comm := R.mul_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem sos_mul (R : OMA.S_mo_156092.CommRing) (x y : R.Carrier) (hx : InSOS R x)
    (hy : InSOS R y) : InSOS R (R.mul x y) := by
  letI := toCR R
  induction hx with
  | zero => rw [R.mul_comm, mul_zero']; exact InSOS.zero
  | sq a =>
    induction hy with
    | zero => rw [mul_zero']; exact InSOS.zero
    | sq b =>
      have : R.mul (R.mul a a) (R.mul b b) = R.mul (R.mul a b) (R.mul a b) := by
        show a * a * (b * b) = a * b * (a * b); ring
      rw [this]; exact InSOS.sq _
    | add y1 y2 _ _ ih1 ih2 => rw [R.left_distrib]; exact InSOS.add _ _ ih1 ih2
  | add x1 x2 _ _ ih1 ih2 =>
    have : R.mul (R.add x1 x2) y = R.add (R.mul x1 y) (R.mul x2 y) := by
      show (x1 + x2) * y = x1 * y + x2 * y; ring
    rw [this]; exact InSOS.add _ _ ih1 ih2

theorem part1 (R : OMA.S_mo_156092.CommRing) :
    IsPreordering R (InSOS R) ∧
      (∀ T : R.Carrier → Prop, IsPreordering R T → ∀ x : R.Carrier, InSOS R x → T x) := by
  refine ⟨⟨InSOS.zero, ?_, InSOS.add, sos_mul R, InSOS.sq⟩, ?_⟩
  · have := InSOS.sq (R := R) R.one
    rwa [R.one_mul] at this
  · rintro T ⟨h0, _, hadd, _, hsq⟩ x hx
    induction hx with
    | zero => exact h0
    | sq a => exact hsq a
    | add _ _ _ _ ih1 ih2 => exact hadd _ _ ih1 ih2

theorem part2 (R : OMA.S_mo_156092.CommRing)
    (hh : ∃ half : R.Carrier, R.mul (R.add R.one R.one) half = R.one) :
      (∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v))) ∧
      (∀ T : R.Carrier → Prop, IsPreordering R T →
        Support R T R.zero ∧
        (∀ a b : R.Carrier, Support R T a → Support R T b → Support R T (R.add a b)) ∧
        (∀ a : R.Carrier, Support R T a → Support R T (R.neg a)) ∧
        (∀ x a : R.Carrier, Support R T a → Support R T (R.mul x a)) ∧
        (T (R.neg R.one) → ∀ x : R.Carrier, T x)) := by
  letI := toCR R
  obtain ⟨h, hh⟩ := hh
  have hh' : (1 + 1) * h = (1 : R.Carrier) := hh
  have dsq : ∀ x : R.Carrier, ∃ u v : R.Carrier, x = R.add (R.mul u u) (R.neg (R.mul v v)) := by
    intro x
    refine ⟨(x + 1) * h, (x - 1) * h, ?_⟩
    show x = (x + 1) * h * ((x + 1) * h) + -((x - 1) * h * ((x - 1) * h))
    linear_combination (-(x * ((1 + 1) * h + 1))) * hh'
  refine ⟨dsq, ?_⟩
  rintro T ⟨h0, h1, hadd, hmul, hsq⟩
  have hn0 : R.neg R.zero = R.zero := by
    show -(0 : R.Carrier) = 0; ring
  have hnn : ∀ a, R.neg (R.neg a) = a := fun a => by
    show -(-a) = a; ring
  refine ⟨⟨h0, by rw [hn0]; exact h0⟩, ?_, ?_, ?_, ?_⟩
  · rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨hadd _ _ ha hb, ?_⟩
    have : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
      show -(a + b) = -a + -b; ring
    rw [this]; exact hadd _ _ ha' hb'
  · rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rw [hnn]; exact ha⟩
  · rintro x a ⟨ha, ha'⟩
    obtain ⟨u, v, hx⟩ := dsq x
    have hx' : x = u * u + -(v * v) := hx
    constructor
    · have : R.mul x a = R.add (R.mul (R.mul u u) a) (R.mul (R.mul v v) (R.neg a)) := by
        show x * a = u * u * a + v * v * -a
        rw [hx']; ring
      rw [this]
      exact hadd _ _ (hmul _ _ (hsq u) ha) (hmul _ _ (hsq v) ha')
    · have : R.neg (R.mul x a) = R.add (R.mul (R.mul u u) (R.neg a)) (R.mul (R.mul v v) a) := by
        show -(x * a) = u * u * -a + v * v * a
        rw [hx']; ring
      rw [this]
      exact hadd _ _ (hmul _ _ (hsq u) ha') (hmul _ _ (hsq v) ha)
  · intro hm x
    obtain ⟨u, v, hx⟩ := dsq x
    have hx' : x = u * u + -(v * v) := hx
    have : x = R.add (R.mul u u) (R.mul (R.mul v v) (R.neg R.one)) := by
      show x = u * u + v * v * -1
      rw [hx']; ring
    rw [this]
    exact hadd _ _ (hsq u) (hmul _ _ (hsq v) hm)

theorem part3 (R : OMA.S_mo_156092.CommRing) (P : R.Carrier → Prop) (hP : IsPrimeCone R P) :
      (∀ a : R.Carrier, P a ∨ P (R.neg a)) ∧
      ¬ Support R P R.one ∧
      (∀ a b : R.Carrier, Support R P (R.mul a b) → Support R P a ∨ Support R P b) := by
  letI := toCR R
  obtain ⟨⟨_, _, _, _, hsq⟩, hn1, hpr⟩ := hP
  refine ⟨fun a => hpr a a (hsq a), fun h => hn1 h.2, ?_⟩
  rintro a b ⟨hab, hab'⟩
  have hnn : R.neg (R.neg b) = b := by show -(-b) = b; ring
  have e1 : R.neg (R.mul a b) = R.mul a (R.neg b) := by show -(a * b) = a * -b; ring
  have e2 : R.mul a b = R.mul (R.neg a) (R.neg b) := by show a * b = -a * -b; ring
  have c1 := hpr a b hab
  have c2 := hpr a (R.neg b) (e1 ▸ hab')
  rw [hnn] at c2
  have c3 := hpr (R.neg a) (R.neg b) (e2 ▸ hab)
  rw [hnn] at c3
  have c4 := hpr (R.neg a) b (by
    have : R.neg (R.mul a b) = R.mul (R.neg a) b := by show -(a * b) = -a * b; ring
    exact this ▸ hab')
  by_cases ha : P a
  · by_cases ha' : P (R.neg a)
    · exact Or.inl ⟨ha, ha'⟩
    · right
      exact ⟨c3.resolve_left ha', c4.resolve_left ha'⟩
  · right
    exact ⟨c2.resolve_left ha, c1.resolve_left ha⟩

theorem part4 (A B : OMA.S_mo_156092.CommRing) (φ : RingHom A B) :
      (∀ a : A.Carrier, InSOS A a → InSOS B (φ.toFun a)) ∧
      (∀ T : B.Carrier → Prop, IsPreordering B T →
        IsPreordering A (fun a => T (φ.toFun a))) ∧
      (∀ P : B.Carrier → Prop, IsPrimeCone B P →
        IsPrimeCone A (fun a => P (φ.toFun a))) := by
  have pre : ∀ T : B.Carrier → Prop, IsPreordering B T →
      IsPreordering A (fun a => T (φ.toFun a)) := by
    rintro T ⟨h0, h1, hadd, hmul, hsq⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show T (φ.toFun A.zero); rw [φ.map_zero]; exact h0
    · show T (φ.toFun A.one); rw [φ.map_one]; exact h1
    · intro x y hx hy; show T (φ.toFun _); rw [φ.map_add]; exact hadd _ _ hx hy
    · intro x y hx hy; show T (φ.toFun _); rw [φ.map_mul]; exact hmul _ _ hx hy
    · intro x; show T (φ.toFun _); rw [φ.map_mul]; exact hsq _
  refine ⟨?_, pre, ?_⟩
  · intro a ha
    induction ha with
    | zero => rw [φ.map_zero]; exact InSOS.zero
    | sq x => rw [φ.map_mul]; exact InSOS.sq _
    | add x y _ _ ih1 ih2 => rw [φ.map_add]; exact InSOS.add _ _ ih1 ih2
  · rintro P ⟨hpre, hn1, hpr⟩
    refine ⟨pre P hpre, ?_, ?_⟩
    · show ¬ P (φ.toFun (A.neg A.one))
      rw [φ.map_neg, φ.map_one]; exact hn1
    · intro a b hab
      show P (φ.toFun a) ∨ P (φ.toFun (A.neg b))
      rw [φ.map_neg]
      apply hpr
      have : φ.toFun (A.mul a b) = B.mul (φ.toFun a) (φ.toFun b) := φ.map_mul a b
      exact this ▸ hab

end OMA.P_mo_156092

/-- Transport the structure to a Mathlib commutative ring so `ring` applies; sums of squares
are closed under products by induction, `x = ((x+1)/2)^2 - ((x-1)/2)^2` gives the support and
`-1` claims, primality of the support is case analysis on the cone axiom, and pullbacks are
checked field by field. -/
theorem OMA.solution : type_of% @OMA.S_mo_156092.main :=
  ⟨OMA.P_mo_156092.part1, OMA.P_mo_156092.part2, OMA.P_mo_156092.part3,
    OMA.P_mo_156092.part4⟩
