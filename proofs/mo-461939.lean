import OMAStatements.S_mo_461939
import Mathlib

namespace OMA.P_mo_461939

open OMA.S_mo_461939

theorem add_zero' (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem mul_one' (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

theorem right_distrib' (R : CRing) (a b c : R.carrier) :
    R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem mul_zero' (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  calc R.mul a R.zero = R.add R.zero (R.mul a R.zero) := (R.zero_add _).symm
    _ = R.add (R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero)) (R.mul a R.zero) := by
        rw [R.add_left_neg]
    _ = R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) :=
        R.add_assoc _ _ _
    _ = R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := by rw [h]
    _ = R.zero := R.add_left_neg _

theorem zero_mul' (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mul_zero']

abbrev toCommRing (R : CRing) : CommRing R.carrier :=
  letI : Add R.carrier := ⟨R.add⟩
  letI : Mul R.carrier := ⟨R.mul⟩
  letI : Neg R.carrier := ⟨R.neg⟩
  letI : Zero R.carrier := ⟨R.zero⟩
  letI : One R.carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.mul_comm
    R.one_mul R.left_distrib

theorem trivial_of_KL (R : CRing) (h : KockLawvere R) : ∀ a b : R.carrier, a = b := by
  classical
  by_cases hD : ∀ d : D R, d.val = R.zero
  · obtain ⟨b, -, huniq⟩ := h (fun _ => R.zero)
    have key : ∀ c : R.carrier, c = b := by
      intro c
      apply huniq
      intro d
      rw [hD d, mul_zero', R.zero_add]
    intro a b'
    rw [key a, key b']
  · exfalso
    push Not at hD
    obtain ⟨d0, hd0⟩ := hD
    obtain ⟨b, hb, -⟩ := h (fun d => if d.val = R.zero then R.zero else R.one)
    have h1 := hb d0
    have hz : (zeroD R).val = R.zero := rfl
    simp only [hz, if_neg hd0, if_true] at h1
    rw [R.zero_add] at h1
    apply hd0
    calc d0.val = R.mul R.one d0.val := (R.one_mul _).symm
      _ = R.mul (R.mul b d0.val) d0.val := by rw [← h1]
      _ = R.mul b (R.mul d0.val d0.val) := R.mul_assoc _ _ _
      _ = R.mul b R.zero := by rw [d0.property]
      _ = R.zero := mul_zero' R b

theorem hom_ext {A B : CRing} (f g : OMA.S_mo_461939.RingHom A B) (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g
  dsimp only at h
  subst h
  rfl

def epsRing (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (A.zero, A.zero)
  one := (A.one, A.zero)
  add := fun p q => (A.add p.1 q.1, A.add p.2 q.2)
  mul := fun p q => (A.mul p.1 q.1, A.add (A.mul p.1 q.2) (A.mul p.2 q.1))
  neg := fun p => (A.neg p.1, A.neg p.2)
  add_assoc := fun a b c => Prod.ext (A.add_assoc _ _ _) (A.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (A.zero_add _) (A.zero_add _)
  add_comm := fun a b => Prod.ext (A.add_comm _ _) (A.add_comm _ _)
  add_left_neg := fun a => Prod.ext (A.add_left_neg _) (A.add_left_neg _)
  mul_assoc := fun a b c => by
    let _ := toCommRing A
    refine Prod.ext (A.mul_assoc _ _ _) ?_
    show (a.1 * b.1) * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1 =
      a.1 * (b.1 * c.2 + b.2 * c.1) + a.2 * (b.1 * c.1)
    ring
  one_mul := fun a => by
    let _ := toCommRing A
    refine Prod.ext (A.one_mul _) ?_
    show (1 : A.carrier) * a.2 + 0 * a.1 = a.2
    ring
  mul_comm := fun a b => by
    let _ := toCommRing A
    refine Prod.ext (A.mul_comm _ _) ?_
    show a.1 * b.2 + a.2 * b.1 = b.1 * a.2 + b.2 * a.1
    ring
  left_distrib := fun a b c => by
    let _ := toCommRing A
    refine Prod.ext (A.left_distrib _ _ _) ?_
    show a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1) =
      (a.1 * b.2 + a.2 * b.1) + (a.1 * c.2 + a.2 * c.1)
    ring

def iota (A : CRing) : OMA.S_mo_461939.RingHom A (epsRing A) where
  toFun := fun a => (a, A.zero)
  map_zero := rfl
  map_one := rfl
  map_add := fun x y => Prod.ext rfl (A.zero_add _).symm
  map_mul := fun x y => by
    let _ := toCommRing A
    refine Prod.ext rfl ?_
    show (0 : A.carrier) = x * 0 + 0 * y
    ring

def proj (A : CRing) : OMA.S_mo_461939.RingHom (epsRing A) A where
  toFun := Prod.fst
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def epsD (A : CRing) : D (epsRing A) :=
  ⟨(A.zero, A.one), by
    let _ := toCommRing A
    refine Prod.ext ?_ ?_
    · show (0 : A.carrier) * 0 = 0
      ring
    · show (0 : A.carrier) * 1 + 1 * 0 = 0
      ring⟩

def psi {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) : OMA.S_mo_461939.RingHom (epsRing A) B where
  toFun := fun p => B.add (φ.toFun p.1) (B.mul (φ.toFun p.2) d.val)
  map_zero := by
    show B.add (φ.toFun A.zero) (B.mul (φ.toFun A.zero) d.val) = B.zero
    rw [φ.map_zero]
    let _ := toCommRing B
    show (0 : B.carrier) + 0 * d.val = 0
    ring
  map_one := by
    show B.add (φ.toFun A.one) (B.mul (φ.toFun A.zero) d.val) = B.one
    rw [φ.map_zero, φ.map_one]
    let _ := toCommRing B
    show (1 : B.carrier) + 0 * d.val = 1
    ring
  map_add := fun x y => by
    show B.add (φ.toFun (A.add x.1 y.1)) (B.mul (φ.toFun (A.add x.2 y.2)) d.val) =
      B.add (B.add (φ.toFun x.1) (B.mul (φ.toFun x.2) d.val))
        (B.add (φ.toFun y.1) (B.mul (φ.toFun y.2) d.val))
    rw [φ.map_add, φ.map_add]
    generalize φ.toFun x.1 = a
    generalize φ.toFun x.2 = b
    generalize φ.toFun y.1 = c
    generalize φ.toFun y.2 = e
    let _ := toCommRing B
    show (a + c) + (b + e) * d.val = (a + b * d.val) + (c + e * d.val)
    ring
  map_mul := fun x y => by
    show B.add (φ.toFun (A.mul x.1 y.1))
        (B.mul (φ.toFun (A.add (A.mul x.1 y.2) (A.mul x.2 y.1))) d.val) =
      B.mul (B.add (φ.toFun x.1) (B.mul (φ.toFun x.2) d.val))
        (B.add (φ.toFun y.1) (B.mul (φ.toFun y.2) d.val))
    rw [φ.map_mul, φ.map_add, φ.map_mul, φ.map_mul]
    have hd := d.property
    generalize φ.toFun x.1 = a
    generalize φ.toFun x.2 = b
    generalize φ.toFun y.1 = c
    generalize φ.toFun y.2 = e
    generalize d.val = δ at hd
    let _ := toCommRing B
    have hd' : δ * δ = 0 := hd
    show a * c + (a * e + b * c) * δ = (a + b * δ) * (c + e * δ)
    linear_combination (-(b * e)) * hd'

theorem psi_iota {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom.comp (psi φ d) (iota A) = φ := by
  apply hom_ext
  funext x
  show B.add (φ.toFun x) (B.mul (φ.toFun A.zero) d.val) = φ.toFun x
  rw [φ.map_zero]
  let _ := toCommRing B
  show φ.toFun x + 0 * d.val = φ.toFun x
  ring

theorem proj_iota (A : CRing) : OMA.S_mo_461939.RingHom.comp (proj A) (iota A) = OMA.S_mo_461939.RingHom.id A :=
  hom_ext _ _ rfl

theorem comp_id' {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) : OMA.S_mo_461939.RingHom.comp φ (OMA.S_mo_461939.RingHom.id A) = φ :=
  hom_ext _ _ rfl

theorem psi_eps {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    (psi φ d).toFun (epsD A).val = d.val := by
  show B.add (φ.toFun A.zero) (B.mul (φ.toFun A.one) d.val) = d.val
  rw [φ.map_zero, φ.map_one]
  let _ := toCommRing B
  show (0 : B.carrier) + 1 * d.val = d.val
  ring

theorem mapD_psi {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    mapD (psi φ d) (epsD A) = d :=
  Subtype.ext (psi_eps φ d)

theorem mapD_proj (A : CRing) : mapD (proj A) (epsD A) = zeroD A :=
  Subtype.ext rfl

theorem klD (A : CRing) (f : InternalDFun A) :
    ∃ b : A.carrier,
      (∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
        f.app B φ d = B.add (φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A)))
          (B.mul (φ.toFun b) d.val)) ∧
      (∀ b' : A.carrier,
        (∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
          f.app B φ d = B.add (φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A)))
            (B.mul (φ.toFun b') d.val)) →
        b' = b) := by
  have c1 : (f.app (epsRing A) (iota A) (epsD A)).1 = f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A) := by
    have h := f.natural (proj A) (iota A) (epsD A)
    rw [proj_iota, mapD_proj] at h
    exact h
  refine ⟨(f.app (epsRing A) (iota A) (epsD A)).2, ?_, ?_⟩
  · intro B φ d
    have h := f.natural (psi φ d) (iota A) (epsD A)
    rw [psi_iota, mapD_psi] at h
    rw [← c1, ← h]
    rfl
  · intro b' hb'
    have h := hb' (epsRing A) (iota A) (epsD A)
    have h2 := congrArg Prod.snd h
    rw [h2]
    let _ := toCommRing A
    show b' = (0 : A.carrier) + (b' * 1 + 0 * 0)
    ring

theorem klR (A : CRing) (f : InternalRFun A) (x : A.carrier) :
    ∃ y : A.carrier,
      (∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
        f.app B φ (B.add (φ.toFun x) d.val) =
          B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y) d.val)) ∧
      (∀ y' : A.carrier,
        (∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
          f.app B φ (B.add (φ.toFun x) d.val) =
            B.add (f.app B φ (φ.toFun x)) (B.mul (φ.toFun y') d.val)) →
        y' = y) := by
  have hι : f.app (epsRing A) (iota A) ((iota A).toFun x) =
      (iota A).toFun (f.app A (OMA.S_mo_461939.RingHom.id A) x) := by
    have h := f.natural (iota A) (OMA.S_mo_461939.RingHom.id A) x
    rw [comp_id'] at h
    exact h.symm
  have c1 : (f.app (epsRing A) (iota A)
      ((epsRing A).add ((iota A).toFun x) (epsD A).val)).1 = f.app A (OMA.S_mo_461939.RingHom.id A) x := by
    have h := f.natural (proj A) (iota A) ((epsRing A).add ((iota A).toFun x) (epsD A).val)
    rw [proj_iota] at h
    have e : (proj A).toFun ((epsRing A).add ((iota A).toFun x) (epsD A).val) = x :=
      add_zero' A x
    rw [e] at h
    exact h
  refine ⟨(f.app (epsRing A) (iota A)
      ((epsRing A).add ((iota A).toFun x) (epsD A).val)).2, ?_, ?_⟩
  · intro B φ d
    have h := f.natural (psi φ d) (iota A) ((epsRing A).add ((iota A).toFun x) (epsD A).val)
    rw [psi_iota] at h
    have e : (psi φ d).toFun ((epsRing A).add ((iota A).toFun x) (epsD A).val) =
        B.add (φ.toFun x) d.val := by
      rw [(psi φ d).map_add, psi_eps]
      have e2 : (psi φ d).toFun ((iota A).toFun x) = φ.toFun x :=
        congrFun (congrArg OMA.S_mo_461939.RingHom.toFun (psi_iota φ d)) x
      rw [e2]
    rw [e] at h
    have h3 := f.natural φ (OMA.S_mo_461939.RingHom.id A) x
    rw [comp_id'] at h3
    rw [← h, ← h3, ← c1]
    rfl
  · intro y' hy'
    have h := hy' (epsRing A) (iota A) (epsD A)
    rw [hι] at h
    have h2 := congrArg Prod.snd h
    rw [h2]
    let _ := toCommRing A
    show y' = (0 : A.carrier) + (y' * 1 + 0 * 0)
    ring

def intRing : CRing where
  carrier := ℤ
  zero := 0
  one := 1
  add := fun a b => a + b
  mul := fun a b => a * b
  neg := fun a => -a
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

end OMA.P_mo_461939

open OMA.S_mo_461939 OMA.P_mo_461939 in
/-- Classically a Kock-Lawvere ring is trivial (a step function on D forces 0 = 1), so the first four parts are vacuous or trivial; the presheaf statements follow from naturality against the dual-number ring A[ε] with its generic nilsquare element. -/
theorem OMA.solution : type_of% @OMA.S_mo_461939.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, klD, klR⟩⟩
  · intro R hKL
    have T := trivial_of_KL R hKL
    exact ⟨fun a b _ => T a b, fun hne => absurd (T _ _) hne⟩
  · intro R hKL hne
    exact absurd (trivial_of_KL R hKL _ _) hne
  · intro R hKL hne
    exact absurd (trivial_of_KL R hKL _ _) hne
  · intro R hKL
    have T := trivial_of_KL R hKL
    exact ⟨fun f x => ⟨R.zero, fun d => T _ _, fun y' _ => T _ _⟩,
      fun f g x y₁ y₂ _ _ d => T _ _, fun f g x y₁ y₂ _ _ d => T _ _,
      fun f g x y₁ y₂ _ _ d => T _ _⟩
  · refine ⟨intRing, fun h => ?_⟩
    have h' : (0 : ℤ) = 1 := h
    omega
