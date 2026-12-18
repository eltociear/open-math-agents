import OMAStatements.S_mo_480751
import Mathlib

namespace OMA.P_mo_480751
open OMA.S_mo_480751

def acg (A : AbGroup) : AddCommGroup A.carrier :=
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : Add A.carrier := ⟨A.add⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg with add_comm := A.add_comm }

instance instAb (A : AbGroup) : AddCommGroup A.carrier := acg A

def toAM {A B : AbGroup} (f : AbHom A B) : A.carrier →+ B.carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

lemma hom_zero {A B : AbGroup} (f : AbHom A B) : f.toFun 0 = 0 := (toAM f).map_zero

lemma hom_add {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y

lemma hom_sub {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAM f).map_sub x y

noncomputable def isoOfBij {A B : AbGroup} (f : AbHom A B) (hi : IsInjective f)
    (hs : IsSurjective f) : AbIso A B where
  toHom := f
  invHom := ⟨fun y => Classical.choose (hs y), fun a b => hi _ _ (by
    rw [f.map_add, Classical.choose_spec (hs a), Classical.choose_spec (hs b),
      Classical.choose_spec (hs (B.add a b))])⟩
  left_inv x := hi _ _ (Classical.choose_spec (hs (f.toFun x)))
  right_inv y := Classical.choose_spec (hs y)

def isoSymm {A B : AbGroup} (e : AbIso A B) : AbIso B A :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def idIso (A : AbGroup) : AbIso A A :=
  ⟨⟨id, fun _ _ => rfl⟩, ⟨id, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

section
variable (D : EHPFreudenthalData)

def hI (x : D.piTarget.carrier) : ℤ := D.h.toFun x

lemma hI_sub (x y : D.piTarget.carrier) : hI D (x - y) = hI D x - hI D y := hom_sub D.h x y
lemma hI_add (x y : D.piTarget.carrier) : hI D (x + y) = hI D x + hI D y := D.h.map_add x y
lemma hI_zero : hI D 0 = 0 := hom_zero D.h

lemma hP (k : ℤ) : hI D (D.P.toFun k) = 2 * k := by
  let g : ℤ →+ ℤ := AddMonoidHom.mk' (fun k => hI D (D.P.toFun k)) (fun a b =>
    (congrArg D.h.toFun (D.P.map_add a b)).trans (D.h.map_add _ _))
  have h1 : g 1 = 2 := D.hopf_whitehead
  have := map_zsmul g k (1 : ℤ)
  rw [smul_eq_mul, mul_one, h1, smul_eq_mul] at this
  show g k = 2 * k
  rw [this, mul_comm]

lemma P0 : D.P.toFun (0 : ℤ) = 0 := hom_zero D.P

lemma kerE (x : D.piTarget.carrier) : hI D x = 0 ↔ ∃ u, D.E.toFun u = x := D.ehp_exact x
lemma kerS (x : D.piTarget.carrier) : D.stab.toFun x = 0 ↔ ∃ k : ℤ, D.P.toFun k = x :=
  D.stab_ker x

lemma pa : IsZeroHom D.E ↔ IsInjective D.h := by
  constructor
  · intro hE x y hxy
    have h0 : hI D (x - y) = 0 := by
      rw [hI_sub]
      exact sub_eq_zero.2 hxy
    obtain ⟨u, hu⟩ := (kerE D _).1 h0
    have := hE u
    rw [hu] at this
    exact sub_eq_zero.1 this
  · intro hinj u
    apply hinj
    have h1 : hI D (D.E.toFun u) = 0 := (kerE D _).2 ⟨u, rfl⟩
    show hI D (D.E.toFun u) = hI D 0
    rw [h1, hI_zero]

lemma ker_inj {x x' : D.piTarget.carrier} (hx : hI D x = 0) (hx' : hI D x' = 0)
    (hs : D.stab.toFun x = D.stab.toFun x') : x = x' := by
  have h0 : D.stab.toFun (x - x') = 0 := by rw [hom_sub, hs, sub_self]
  obtain ⟨k, hk⟩ := (kerS D _).1 h0
  have h1 : hI D (D.P.toFun k) = 0 := by rw [hk, hI_sub, hx, hx', sub_self]
  rw [hP] at h1
  obtain rfl : k = 0 := by omega
  rw [P0] at hk
  exact sub_eq_zero.1 hk.symm

def kstab : AbHom (kerGroup D.h) D.piStable :=
  ⟨fun x => D.stab.toFun x.val, fun x y => D.stab.map_add x.val y.val⟩

lemma kstab_inj : IsInjective (kstab D) := fun x y h => Subtype.ext (ker_inj D x.2 y.2 h)

lemma kerTriv_of_E (hE : IsZeroHom D.E) (x : D.piTarget.carrier) (hx : hI D x = 0) : x = 0 := by
  obtain ⟨u, rfl⟩ := (kerE D x).1 hx
  exact hE u

lemma E_of_kerTriv (h : ∀ x, hI D x = 0 → x = 0) : IsZeroHom D.E :=
  fun u => h _ ((kerE D _).2 ⟨u, rfl⟩)

lemma stab_par {x x' : D.piTarget.carrier} (hs : D.stab.toFun x = D.stab.toFun x') :
    (hI D x % 2 = hI D x' % 2) := by
  have h0 : D.stab.toFun (x - x') = 0 := by rw [hom_sub, hs, sub_self]
  obtain ⟨k, hk⟩ := (kerS D _).1 h0
  have h1 := congrArg (hI D) hk
  rw [hP, hI_sub] at h1
  omega

section two
variable (h2 : HasHopfInvTwoOnly D)
include h2

lemma kstab_surj : IsSurjective (kstab D) := by
  intro y
  obtain ⟨x, rfl⟩ := D.stab_surj y
  obtain ⟨k, hk⟩ := h2 x
  refine ⟨⟨x - D.P.toFun k, ?_⟩, ?_⟩
  · show hI D (x - D.P.toFun k) = 0
    rw [hI_sub, hP]
    exact sub_eq_zero.2 hk
  · show D.stab.toFun (x - D.P.toFun k) = D.stab.toFun x
    rw [hom_sub, (kerS D _).2 ⟨k, rfl⟩, sub_zero]

lemma pb2 : IsZeroHom D.E ↔ IsTrivialGroup D.piStable := by
  constructor
  · intro hE y
    obtain ⟨⟨x, hx⟩, rfl⟩ := kstab_surj D h2 y
    show D.stab.toFun x = 0
    rw [kerTriv_of_E D hE x hx]
    exact hom_zero _
  · intro ht
    apply E_of_kerTriv
    intro x hx
    have := kstab_inj D ⟨x, hx⟩ ⟨0, hI_zero D⟩ ((ht _).trans (ht _).symm)
    exact congrArg Subtype.val this

lemma pb3 (hE : IsZeroHom D.E) : Nonempty (AbIso D.piTarget intGroup) := by
  refine ⟨isoSymm (isoOfBij D.P ?_ ?_)⟩
  · intro (a : ℤ) (b : ℤ) hab
    have := congrArg (hI D) hab
    rw [hP, hP] at this
    show (a : ℤ) = b
    omega
  · intro x
    obtain ⟨k, hk⟩ := h2 x
    refine ⟨k, ?_⟩
    have : x - D.P.toFun k = 0 := kerTriv_of_E D hE _ (by
      rw [hI_sub, hP]; exact sub_eq_zero.2 hk)
    exact (sub_eq_zero.1 this).symm

lemma pb4 : ∀ (d : Nat) (hd : 2 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
    IsSurjective q → ¬ IsZeroHom D.E := by
  intro d hd q hq hE
  obtain ⟨y, hy⟩ := hq ⟨1, by omega⟩
  have ht := (pb2 D h2).1 hE y
  rw [ht] at hy
  have h3 : (⟨1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := hy.symm.trans (hom_zero q)
  exact absurd (congrArg Fin.val h3) (by simp)

end two

noncomputable def pre (y : D.piStable.carrier) : D.piTarget.carrier :=
  Classical.choose (D.stab_surj y)

lemma pre_spec (y : D.piStable.carrier) : D.stab.toFun (pre D y) = y :=
  Classical.choose_spec (D.stab_surj y)

noncomputable def pmap : AbHom D.piStable (zModGroup 2 (by omega)) where
  toFun y := ⟨(hI D (pre D y) % 2).toNat, by omega⟩
  map_add y1 y2 := by
    have hs : D.stab.toFun (pre D (D.piStable.add y1 y2)) =
        D.stab.toFun (pre D y1 + pre D y2) := by
      rw [pre_spec, hom_add, pre_spec, pre_spec]
      rfl
    have := stab_par D hs
    rw [hI_add] at this
    apply Fin.ext
    show (hI D (pre D (D.piStable.add y1 y2)) % 2).toNat =
      ((hI D (pre D y1) % 2).toNat + (hI D (pre D y2) % 2).toNat) % 2
    omega

lemma pmap_stab (x : D.piTarget.carrier) : ((pmap D).toFun (D.stab.toFun x)).val = (hI D x % 2).toNat := by
  have := stab_par D (pre_spec D (D.stab.toFun x))
  show (hI D (pre D (D.stab.toFun x)) % 2).toNat = _
  omega

lemma pmap_exact (b : D.piStable.carrier) :
    (pmap D).toFun b = (zModGroup 2 (by omega)).zero ↔ ∃ a, (kstab D).toFun a = b := by
  constructor
  · intro hb
    have hv := congrArg Fin.val hb
    rw [← pre_spec D b, pmap_stab] at hv
    change (hI D (pre D b) % 2).toNat = 0 at hv
    obtain ⟨k, hk⟩ : ∃ k, hI D (pre D b) = 2 * k := ⟨hI D (pre D b) / 2, by omega⟩
    refine ⟨⟨pre D b - D.P.toFun k, ?_⟩, ?_⟩
    · show hI D (pre D b - D.P.toFun k) = 0
      rw [hI_sub, hP, hk, sub_self]
    · show D.stab.toFun (pre D b - D.P.toFun k) = b
      rw [hom_sub, (kerS D _).2 ⟨k, rfl⟩, sub_zero, pre_spec]
  · rintro ⟨⟨a, ha⟩, rfl⟩
    apply Fin.ext
    rw [show (kstab D).toFun ⟨a, ha⟩ = D.stab.toFun a from rfl, pmap_stab]
    change hI D a = 0 at ha
    rw [ha]
    rfl

section one
variable {g : D.piTarget.carrier} (hg : hI D g = 1)
include hg

lemma pmap_surj : IsSurjective (pmap D) := by
  intro t
  rcases t with ⟨t, ht⟩
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · refine ⟨D.stab.toFun 0, Fin.ext ?_⟩
    rw [pmap_stab, hI_zero]
    rfl
  · refine ⟨D.stab.toFun g, Fin.ext ?_⟩
    rw [pmap_stab, hg]
    rfl

lemma pc1 : ∃ (i : AbHom (kerGroup D.h) D.piStable)
           (p : AbHom D.piStable (zModGroup 2 (by omega))),
          IsShortExact (kerGroup D.h) D.piStable (zModGroup 2 (by omega)) i p :=
  ⟨kstab D, pmap D, kstab_inj D, pmap_surj D hg, pmap_exact D⟩

lemma pc2 : IsZeroHom D.E ↔ Nonempty (AbIso D.piStable (zModGroup 2 (by omega))) := by
  constructor
  · intro hE
    refine ⟨isoOfBij (pmap D) ?_ (pmap_surj D hg)⟩
    have hz : ∀ b, (pmap D).toFun b = 0 → b = 0 := by
      intro b hb
      obtain ⟨⟨a, ha⟩, rfl⟩ := (pmap_exact D b).1 hb
      show D.stab.toFun a = 0
      rw [kerTriv_of_E D hE a ha]
      exact hom_zero _
    intro b b' hbb
    have : (pmap D).toFun (b - b') = 0 := by rw [hom_sub, hbb, sub_self]
    exact sub_eq_zero.1 (hz _ this)
  · rintro ⟨e⟩
    let f : Fin 2 → Fin 2 := fun j => (pmap D).toFun (e.invHom.toFun j)
    have fs : Function.Surjective f := by
      intro t
      obtain ⟨y, rfl⟩ := pmap_surj D hg t
      refine ⟨e.toHom.toFun y, ?_⟩
      show (pmap D).toFun (e.invHom.toFun (e.toHom.toFun y)) = _
      rw [e.left_inv]
    have fi : Function.Injective f := Finite.injective_iff_surjective.2 fs
    have pinj : IsInjective (pmap D) := by
      intro b b' h
      have : f (e.toHom.toFun b) = f (e.toHom.toFun b') := by simp only [f, e.left_inv]; exact h
      have := congrArg e.invHom.toFun (fi this)
      rwa [e.left_inv, e.left_inv] at this
    apply E_of_kerTriv
    intro x hx
    have h1 : (pmap D).toFun ((kstab D).toFun ⟨x, hx⟩) =
        (pmap D).toFun ((kstab D).toFun ⟨0, hI_zero D⟩) :=
      ((pmap_exact D _).2 ⟨_, rfl⟩).trans ((pmap_exact D _).2 ⟨_, rfl⟩).symm
    exact congrArg Subtype.val (kstab_inj D _ _ (pinj _ _ h1))

lemma pc3 (hE : IsZeroHom D.E) : Nonempty (AbIso D.piTarget intGroup) := by
  refine ⟨isoOfBij D.h ((pa D).1 hE) ?_⟩
  intro n
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' n
  · refine ⟨D.P.toFun k, ?_⟩
    show hI D _ = n
    rw [hP, hk]
  · refine ⟨D.P.toFun k + g, ?_⟩
    show hI D _ = n
    rw [hI_add, hP, hg, hk]

lemma pc4 : ∀ (d : Nat) (hd : 3 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
    IsSurjective q → ¬ IsZeroHom D.E := by
  intro d hd q hq hE
  obtain ⟨e⟩ := (pc2 D hg).1 hE
  let f : Fin 2 → Fin d := fun j => q.toFun (e.invHom.toFun j)
  have fs : Function.Surjective f := by
    intro t
    obtain ⟨y, rfl⟩ := hq t
    refine ⟨e.toHom.toFun y, ?_⟩
    show q.toFun (e.invHom.toFun (e.toHom.toFun y)) = _
    rw [e.left_inv]
  have := Fintype.card_le_of_surjective f fs
  simp at this
  omega

end one

end

lemma part1 : ∀ D : EHPFreudenthalData,
      (IsZeroHom D.E ↔ IsInjective D.h) ∧
      (HasHopfInvTwoOnly D →
        Nonempty (AbIso (kerGroup D.h) D.piStable) ∧
        (IsZeroHom D.E ↔ IsTrivialGroup D.piStable) ∧
        (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
        (∀ (d : Nat) (hd : 2 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
          IsSurjective q → ¬ IsZeroHom D.E)) ∧
      (HasHopfInvOne D →
        (∃ (i : AbHom (kerGroup D.h) D.piStable)
           (p : AbHom D.piStable (zModGroup 2 (by omega))),
          IsShortExact (kerGroup D.h) D.piStable (zModGroup 2 (by omega)) i p) ∧
        (IsZeroHom D.E ↔ Nonempty (AbIso D.piStable (zModGroup 2 (by omega)))) ∧
        (IsZeroHom D.E → Nonempty (AbIso D.piTarget intGroup)) ∧
        (∀ (d : Nat) (hd : 3 ≤ d) (q : AbHom D.piStable (zModGroup d (by omega))),
          IsSurjective q → ¬ IsZeroHom D.E)) := by
  intro D
  refine ⟨pa D, fun h2 => ⟨⟨isoOfBij (kstab D) (kstab_inj D) (kstab_surj D h2)⟩, pb2 D h2,
    pb3 D h2, pb4 D h2⟩, fun ⟨g, hg⟩ => ⟨pc1 D hg, pc2 D hg, pc3 D hg, pc4 D hg⟩⟩

/-! Concrete data. -/

def prodZ (n : ℕ) (hn : 0 < n) : AbGroup where
  carrier := Int × Fin n
  zero := (0, (zModGroup n hn).zero)
  add x y := (x.1 + y.1, (zModGroup n hn).add x.2 y.2)
  neg x := (-x.1, (zModGroup n hn).neg x.2)
  add_assoc a b c := Prod.ext (Int.add_assoc _ _ _) ((zModGroup n hn).add_assoc _ _ _)
  zero_add a := Prod.ext (Int.zero_add _) ((zModGroup n hn).zero_add _)
  add_comm a b := Prod.ext (Int.add_comm _ _) ((zModGroup n hn).add_comm _ _)
  add_left_neg a := Prod.ext (Int.add_left_neg _) ((zModGroup n hn).add_left_neg _)

def twoData (n : ℕ) (hn : 0 < n) : EHPFreudenthalData where
  piUnstable := zModGroup n hn
  piTarget := prodZ n hn
  piStable := zModGroup n hn
  E := ⟨fun b => ((0 : ℤ), b), fun x y => Prod.ext rfl rfl⟩
  h := ⟨fun x => 2 * (x : Int × Fin n).1, fun x y => by
    show 2 * ((x : Int × Fin n).1 + (y : Int × Fin n).1) = 2 * x.1 + 2 * y.1
    ring⟩
  P := ⟨fun k => (k, (zModGroup n hn).zero), fun x y =>
    Prod.ext rfl ((zModGroup n hn).zero_add _).symm⟩
  stab := ⟨fun x => (x : Int × Fin n).2, fun x y => rfl⟩
  ehp_exact x := by
    show 2 * (x : Int × Fin n).1 = 0 ↔ ∃ u, ((0 : ℤ), u) = x
    constructor
    · intro h
      exact ⟨x.2, Prod.ext (by show (0 : ℤ) = x.1; omega) rfl⟩
    · rintro ⟨u, rfl⟩
      rfl
  stab_surj y := ⟨((0 : ℤ), y), rfl⟩
  stab_ker x := by
    show (x : Int × Fin n).2 = (zModGroup n hn).zero ↔ ∃ k : ℤ, (k, (zModGroup n hn).zero) = x
    constructor
    · intro h
      exact ⟨x.1, Prod.ext rfl h.symm⟩
    · rintro ⟨k, rfl⟩
      rfl
  hopf_whitehead := rfl

def oneData1 : EHPFreudenthalData where
  piUnstable := zModGroup 1 (by omega)
  piTarget := prodZ 1 (by omega)
  piStable := zModGroup 2 (by omega)
  E := ⟨fun b => ((0 : ℤ), b), fun x y => Prod.ext rfl rfl⟩
  h := ⟨fun x => (x : Int × Fin 1).1, fun x y => rfl⟩
  P := ⟨fun (k : ℤ) => (2 * k, ⟨(k % 1).toNat, by omega⟩), fun (x : ℤ) (y : ℤ) => by
    apply Prod.ext
    · show 2 * (x + y) = 2 * x + 2 * y
      ring
    · apply Fin.ext
      show ((x + y) % (1 : ℤ)).toNat = ((x % (1 : ℤ)).toNat + (y % (1 : ℤ)).toNat) % 1
      omega⟩
  stab := ⟨fun x => ⟨(((x : Int × Fin 1).1 - 2 * (x.2.val : ℤ)) % 2).toNat, by omega⟩, fun x y => by
    apply Fin.ext
    show (((x : Int × Fin 1).1 + (y : Int × Fin 1).1 - 2 * (((x.2.val + y.2.val) % 1 : ℕ) : ℤ)) % 2).toNat =
      (((x.1 - 2 * (x.2.val : ℤ)) % 2).toNat + ((y.1 - 2 * (y.2.val : ℤ)) % 2).toNat) % 2
    have := x.2.isLt
    have := y.2.isLt
    omega⟩
  ehp_exact x := by
    show (x : Int × Fin 1).1 = 0 ↔ ∃ u, ((0 : ℤ), u) = x
    constructor
    · intro h
      exact ⟨x.2, Prod.ext h.symm rfl⟩
    · rintro ⟨u, rfl⟩
      rfl
  stab_surj y := ⟨(((y.val : ℕ) : ℤ), ⟨0, by omega⟩), by
    apply Fin.ext
    show ((((y.val : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) % 2).toNat = y.val
    have := y.isLt
    omega⟩
  stab_ker x := by
    show (⟨(((x : Int × Fin 1).1 - 2 * (x.2.val : ℤ)) % 2).toNat, _⟩ : Fin 2) = ⟨0, _⟩ ↔
      ∃ k : ℤ, ((2 * k, ⟨(k % 1).toNat, _⟩) : Int × Fin 1) = x
    have := x.2.isLt
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      refine ⟨x.1 / 2, Prod.ext ?_ (Fin.ext ?_)⟩
      · show 2 * (x.1 / 2) = x.1
        omega
      · show ((x.1 / 2) % 1).toNat = x.2.val
        omega
    · rintro ⟨k, rfl⟩
      apply Fin.ext
      show ((2 * k - 2 * (((k % 1).toNat : ℕ) : ℤ)) % 2).toNat = 0
      omega
  hopf_whitehead := rfl

def oneData12 : EHPFreudenthalData where
  piUnstable := zModGroup 12 (by omega)
  piTarget := prodZ 12 (by omega)
  piStable := zModGroup 24 (by omega)
  E := ⟨fun b => ((0 : ℤ), b), fun x y => Prod.ext rfl rfl⟩
  h := ⟨fun x => (x : Int × Fin 12).1, fun x y => rfl⟩
  P := ⟨fun (k : ℤ) => (2 * k, ⟨(k % 12).toNat, by omega⟩), fun (x : ℤ) (y : ℤ) => by
    apply Prod.ext
    · show 2 * (x + y) = 2 * x + 2 * y
      ring
    · apply Fin.ext
      show ((x + y) % (12 : ℤ)).toNat = ((x % (12 : ℤ)).toNat + (y % (12 : ℤ)).toNat) % 12
      omega⟩
  stab := ⟨fun x => ⟨(((x : Int × Fin 12).1 - 2 * (x.2.val : ℤ)) % 24).toNat, by omega⟩, fun x y => by
    apply Fin.ext
    show (((x : Int × Fin 12).1 + (y : Int × Fin 12).1 - 2 * (((x.2.val + y.2.val) % 12 : ℕ) : ℤ)) % 24).toNat =
      (((x.1 - 2 * (x.2.val : ℤ)) % 24).toNat + ((y.1 - 2 * (y.2.val : ℤ)) % 24).toNat) % 24
    have := x.2.isLt
    have := y.2.isLt
    omega⟩
  ehp_exact x := by
    show (x : Int × Fin 12).1 = 0 ↔ ∃ u, ((0 : ℤ), u) = x
    constructor
    · intro h
      exact ⟨x.2, Prod.ext h.symm rfl⟩
    · rintro ⟨u, rfl⟩
      rfl
  stab_surj y := ⟨(((y.val : ℕ) : ℤ), ⟨0, by omega⟩), by
    apply Fin.ext
    show ((((y.val : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) % 24).toNat = y.val
    have := y.isLt
    omega⟩
  stab_ker x := by
    show (⟨(((x : Int × Fin 12).1 - 2 * (x.2.val : ℤ)) % 24).toNat, _⟩ : Fin 24) = ⟨0, _⟩ ↔
      ∃ k : ℤ, ((2 * k, ⟨(k % 12).toNat, _⟩) : Int × Fin 12) = x
    have := x.2.isLt
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      refine ⟨x.1 / 2, Prod.ext ?_ (Fin.ext ?_)⟩
      · show 2 * (x.1 / 2) = x.1
        omega
      · show ((x.1 / 2) % 12).toNat = x.2.val
        omega
    · rintro ⟨k, rfl⟩
      apply Fin.ext
      show ((2 * k - 2 * (((k % 12).toNat : ℕ) : ℤ)) % 24).toNat = 0
      omega
  hopf_whitehead := rfl

def oneData120 : EHPFreudenthalData where
  piUnstable := zModGroup 120 (by omega)
  piTarget := prodZ 120 (by omega)
  piStable := zModGroup 240 (by omega)
  E := ⟨fun b => ((0 : ℤ), b), fun x y => Prod.ext rfl rfl⟩
  h := ⟨fun x => (x : Int × Fin 120).1, fun x y => rfl⟩
  P := ⟨fun (k : ℤ) => (2 * k, ⟨(k % 120).toNat, by omega⟩), fun (x : ℤ) (y : ℤ) => by
    apply Prod.ext
    · show 2 * (x + y) = 2 * x + 2 * y
      ring
    · apply Fin.ext
      show ((x + y) % (120 : ℤ)).toNat = ((x % (120 : ℤ)).toNat + (y % (120 : ℤ)).toNat) % 120
      omega⟩
  stab := ⟨fun x => ⟨(((x : Int × Fin 120).1 - 2 * (x.2.val : ℤ)) % 240).toNat, by omega⟩, fun x y => by
    apply Fin.ext
    show (((x : Int × Fin 120).1 + (y : Int × Fin 120).1 - 2 * (((x.2.val + y.2.val) % 120 : ℕ) : ℤ)) % 240).toNat =
      (((x.1 - 2 * (x.2.val : ℤ)) % 240).toNat + ((y.1 - 2 * (y.2.val : ℤ)) % 240).toNat) % 240
    have := x.2.isLt
    have := y.2.isLt
    omega⟩
  ehp_exact x := by
    show (x : Int × Fin 120).1 = 0 ↔ ∃ u, ((0 : ℤ), u) = x
    constructor
    · intro h
      exact ⟨x.2, Prod.ext h.symm rfl⟩
    · rintro ⟨u, rfl⟩
      rfl
  stab_surj y := ⟨(((y.val : ℕ) : ℤ), ⟨0, by omega⟩), by
    apply Fin.ext
    show ((((y.val : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) % 240).toNat = y.val
    have := y.isLt
    omega⟩
  stab_ker x := by
    show (⟨(((x : Int × Fin 120).1 - 2 * (x.2.val : ℤ)) % 240).toNat, _⟩ : Fin 240) = ⟨0, _⟩ ↔
      ∃ k : ℤ, ((2 * k, ⟨(k % 120).toNat, _⟩) : Int × Fin 120) = x
    have := x.2.isLt
    constructor
    · intro h
      have hv := congrArg Fin.val h
      simp only at hv
      refine ⟨x.1 / 2, Prod.ext ?_ (Fin.ext ?_)⟩
      · show 2 * (x.1 / 2) = x.1
        omega
      · show ((x.1 / 2) % 120).toNat = x.2.val
        omega
    · rintro ⟨k, rfl⟩
      apply Fin.ext
      show ((2 * k - 2 * (((k % 120).toNat : ℕ) : ℤ)) % 240).toNat = 0
      omega
  hopf_whitehead := rfl

end OMA.P_mo_480751

open OMA.S_mo_480751 OMA.P_mo_480751

/-- Part (1) follows from the exact sequences (h ∘ P = 2·, stabilization restricted to ker h is
injective, a parity map on π^S detects odd Hopf invariant); part (2) is omega; part (3) uses the
explicit models Z × Z/n with Hopf invariant (a,b) ↦ a or 2a. -/
theorem OMA.solution : type_of% @OMA.S_mo_480751.main := by
  refine ⟨part1, fun m h1 h2 => by omega, ?_⟩
  refine ⟨oneData1, oneData12, twoData 1 (by omega),
    oneData120, twoData 3 (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨(1, ⟨0, by omega⟩), rfl⟩, ⟨idIso _⟩, ?_⟩
    intro u
    exact Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _)
  · refine ⟨⟨(1, ⟨0, by omega⟩), rfl⟩, ⟨idIso _⟩, ?_⟩
    intro hE
    have := congrArg (fun p : Int × Fin 12 => p.2.val) (hE ⟨1, by omega⟩)
    exact absurd this (by decide)
  · refine ⟨fun x => ⟨(x : Int × Fin 1).1, rfl⟩, fun x => Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    intro u
    exact Prod.ext rfl (Subsingleton.elim (α := Fin 1) _ _)
  · refine ⟨⟨(1, ⟨0, by omega⟩), rfl⟩, ⟨idIso _⟩, ?_⟩
    intro hE
    have := congrArg (fun p : Int × Fin 120 => p.2.val) (hE ⟨1, by omega⟩)
    exact absurd this (by decide)
  · refine ⟨fun x => ⟨(x : Int × Fin 3).1, rfl⟩, ⟨idIso _⟩, ?_⟩
    intro hE
    have := congrArg (fun p : Int × Fin 3 => p.2.val) (hE ⟨1, by omega⟩)
    exact absurd this (by decide)
