import OMAStatements.S_mo_168056
import Mathlib

namespace OMA.P_mo_168056
open OMA.S_mo_168056 hiding Ring

variable {S : OMA.S_mo_168056.Ring}

instance instZeroM (M : SMod S) : Zero M.Carrier := ⟨M.zero⟩
instance instAddM (M : SMod S) : Add M.Carrier := ⟨M.add⟩
instance instNegM (M : SMod S) : Neg M.Carrier := ⟨M.neg⟩

instance instACGM (M : SMod S) : AddCommGroup M.Carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub := fun a b => M.add a (M.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg

lemma hom_zero {X Y : SMod S} (h : SModHom X Y) : h.toFun X.zero = Y.zero := by
  have e : h.toFun X.zero + h.toFun X.zero = h.toFun X.zero := by
    have := h.map_add X.zero X.zero
    rw [X.zero_add] at this
    exact this.symm
  have e' : h.toFun X.zero = 0 := by simpa using e
  exact e'

lemma hom_neg {X Y : SMod S} (h : SModHom X Y) (x : X.Carrier) :
    h.toFun (X.neg x) = Y.neg (h.toFun x) := by
  have e : h.toFun (X.neg x) + h.toFun x = 0 := by
    have := h.map_add (X.neg x) x
    rw [X.add_left_neg, hom_zero] at this
    exact this.symm
  exact eq_neg_of_add_eq_zero_left e

lemma hom_sub {X Y : SMod S} (h : SModHom X Y) (x y : X.Carrier) :
    h.toFun (X.sub x y) = Y.sub (h.toFun x) (h.toFun y) := by
  unfold SMod.sub
  rw [h.map_add, hom_neg]

lemma act_zero (M : SMod S) (s : S.Carrier) : M.act s M.zero = M.zero := by
  have e : M.act s M.zero + M.act s M.zero = M.act s M.zero := by
    have := M.act_add s M.zero M.zero
    rw [M.zero_add] at this
    exact this.symm
  have e' : M.act s M.zero = 0 := by simpa using e
  exact e'

lemma act_neg (M : SMod S) (s : S.Carrier) (x : M.Carrier) :
    M.act s (M.neg x) = M.neg (M.act s x) := by
  have e : M.act s (M.neg x) + M.act s x = 0 := by
    have := M.act_add s (M.neg x) x
    rw [M.add_left_neg, act_zero] at this
    exact this.symm
  exact eq_neg_of_add_eq_zero_left e

lemma neg_zero' (M : SMod S) : M.neg M.zero = M.zero :=
  (neg_zero : -(0 : M.Carrier) = 0)

lemma sub_sub_zero' (M : SMod S) (w : M.Carrier) : M.sub w (M.sub w M.zero) = M.zero := by
  show w - (w - 0) = 0
  abel

def kerMod {Z W : SMod S} (δ : SModHom Z W) : SMod S where
  Carrier := {z : Z.Carrier // δ.toFun z = W.zero}
  zero := ⟨Z.zero, hom_zero δ⟩
  add := fun a b => ⟨Z.add a.1 b.1, by rw [δ.map_add, a.2, b.2, W.zero_add]⟩
  neg := fun a => ⟨Z.neg a.1, by rw [hom_neg, a.2]; exact neg_zero' W⟩
  act := fun s a => ⟨Z.act s a.1, by rw [δ.map_act, a.2, act_zero]⟩
  add_assoc := fun a b c => Subtype.ext (Z.add_assoc _ _ _)
  zero_add := fun a => Subtype.ext (Z.zero_add _)
  add_zero := fun a => Subtype.ext (Z.add_zero _)
  add_left_neg := fun a => Subtype.ext (Z.add_left_neg _)
  add_comm := fun a b => Subtype.ext (Z.add_comm _ _)
  act_add := fun s x y => Subtype.ext (Z.act_add _ _ _)
  add_act := fun s t x => Subtype.ext (Z.add_act _ _ _)
  mul_act := fun s t x => Subtype.ext (Z.mul_act _ _ _)
  one_act := fun x => Subtype.ext (Z.one_act _)

def homSub {X Y : SMod S} (f g : SModHom X Y) : SModHom X Y where
  toFun := fun x => Y.sub (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    show (f.toFun (X.add x y)) - (g.toFun (X.add x y)) =
      (f.toFun x - g.toFun x) + (f.toFun y - g.toFun y)
    rw [f.map_add, g.map_add]
    show (f.toFun x + f.toFun y) - (g.toFun x + g.toFun y) = _
    abel
  map_act := fun s x => by
    unfold SMod.sub
    rw [f.map_act, g.map_act, Y.act_add, act_neg]

variable {N : SMod S}

def lift (P : ProjResolution N) (n : ℕ) {Y Z W : SMod S} (D : SModHom Y Z) (δ : SModHom Z W)
    (hD : ∀ y, δ.toFun (D.toFun y) = W.zero)
    (sec : ∀ z, δ.toFun z = W.zero → {y : Y.Carrier // D.toFun y = z})
    (F : SModHom (P.obj n) Z) (hF : ∀ x, δ.toFun (F.toFun x) = W.zero) :
    {G : SModHom (P.obj n) Y // ∀ x, D.toFun (G.toFun x) = F.toFun x} :=
  let r := P.proj n Y (kerMod δ)
    ⟨fun y => ⟨D.toFun y, hD y⟩, fun x y => Subtype.ext (D.map_add x y),
      fun s x => Subtype.ext (D.map_act s x)⟩
    (fun (b : {z : Z.Carrier // δ.toFun z = W.zero}) => (sec b.1 b.2).1)
    (fun (b : {z : Z.Carrier // δ.toFun z = W.zero}) => Subtype.ext (sec b.1 b.2).2)
    ⟨fun x => ⟨F.toFun x, hF x⟩, fun x y => Subtype.ext (F.map_add x y),
      fun s x => Subtype.ext (F.map_act s x)⟩
  ⟨r.1, fun x => congrArg Subtype.val (r.2 x)⟩

structure St (P Q : ProjResolution N) (n : ℕ) where
  a : SModHom (P.obj n) (Q.obj n)
  b : SModHom (P.obj (n + 1)) (Q.obj (n + 1))
  h : ∀ x, (Q.d n).toFun (b.toFun x) = a.toFun ((P.d n).toFun x)

def f0 (P Q : ProjResolution N) :
    {f : SModHom (P.obj 0) (Q.obj 0) // ∀ x, Q.aug.toFun (f.toFun x) = P.aug.toFun x} :=
  P.proj 0 (Q.obj 0) N Q.aug Q.aug_sec Q.aug_sec_eq P.aug

def f1 (P Q : ProjResolution N) :
    {c : SModHom (P.obj 1) (Q.obj 1) //
      ∀ x, (Q.d 0).toFun (c.toFun x) = (f0 P Q).1.toFun ((P.d 0).toFun x)} :=
  lift P 1 (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec (SModHom.comp (f0 P Q).1 (P.d 0)) (fun x => by
    show Q.aug.toFun ((f0 P Q).1.toFun ((P.d 0).toFun x)) = _
    rw [(f0 P Q).2, P.aug_d0])

def nextF (P Q : ProjResolution N) (n : ℕ) (a : SModHom (P.obj n) (Q.obj n))
    (b : SModHom (P.obj (n + 1)) (Q.obj (n + 1)))
    (h : ∀ x, (Q.d n).toFun (b.toFun x) = a.toFun ((P.d n).toFun x)) :
    {c : SModHom (P.obj (n + 2)) (Q.obj (n + 2)) //
      ∀ x, (Q.d (n + 1)).toFun (c.toFun x) = b.toFun ((P.d (n + 1)).toFun x)} :=
  lift P (n + 2) (Q.d (n + 1)) (Q.d n) (Q.d_comp n) (Q.d_sec n)
    (SModHom.comp b (P.d (n + 1))) (fun x => by
      show (Q.d n).toFun (b.toFun ((P.d (n + 1)).toFun x)) = _
      rw [h, P.d_comp, hom_zero])

def seqF (P Q : ProjResolution N) : (n : ℕ) → St P Q n
  | 0 => ⟨(f0 P Q).1, (f1 P Q).1, (f1 P Q).2⟩
  | n + 1 => ⟨(seqF P Q n).b,
      (nextF P Q n (seqF P Q n).a (seqF P Q n).b (seqF P Q n).h).1,
      (nextF P Q n (seqF P Q n).a (seqF P Q n).b (seqF P Q n).h).2⟩

def cmap (P Q : ProjResolution N) : ChainMap P Q where
  f := fun n => (seqF P Q n).a
  comm_aug := (f0 P Q).2
  comm_d := fun n x => (seqF P Q n).h x

structure HSt {P Q : ProjResolution N} (u v : ChainMap P Q) (n : ℕ) where
  a : SModHom (P.obj n) (Q.obj (n + 1))
  b : SModHom (P.obj (n + 1)) (Q.obj (n + 2))
  h : ∀ x, (Q.d (n + 1)).toFun (b.toFun x) =
    (Q.obj (n + 1)).sub ((Q.obj (n + 1)).sub ((u.f (n + 1)).toFun x) ((v.f (n + 1)).toFun x))
      (a.toFun ((P.d n).toFun x))

def s0 {P Q : ProjResolution N} (u v : ChainMap P Q) :
    {s : SModHom (P.obj 0) (Q.obj 1) //
      ∀ x, (Q.d 0).toFun (s.toFun x) = (Q.obj 0).sub ((u.f 0).toFun x) ((v.f 0).toFun x)} :=
  lift P 0 (Q.d 0) Q.aug Q.aug_d0 Q.d0_sec (homSub (u.f 0) (v.f 0)) (fun x => by
    show Q.aug.toFun ((Q.obj 0).sub ((u.f 0).toFun x) ((v.f 0).toFun x)) = _
    rw [hom_sub, u.comm_aug, v.comm_aug]
    exact sub_self _)

def nextS {P Q : ProjResolution N} (u v : ChainMap P Q) (n : ℕ)
    (a : SModHom (P.obj n) (Q.obj (n + 1)))
    (hI : ∀ x : (P.obj (n + 1)).Carrier, (Q.d n).toFun
      ((Q.obj (n + 1)).sub ((Q.obj (n + 1)).sub ((u.f (n + 1)).toFun x) ((v.f (n + 1)).toFun x))
        (a.toFun ((P.d n).toFun x))) = (Q.obj n).zero) :
    {b : SModHom (P.obj (n + 1)) (Q.obj (n + 2)) //
      ∀ x, (Q.d (n + 1)).toFun (b.toFun x) =
        (Q.obj (n + 1)).sub
          ((Q.obj (n + 1)).sub ((u.f (n + 1)).toFun x) ((v.f (n + 1)).toFun x))
          (a.toFun ((P.d n).toFun x))} :=
  lift P (n + 1) (Q.d (n + 1)) (Q.d n) (Q.d_comp n) (Q.d_sec n)
    (homSub (homSub (u.f (n + 1)) (v.f (n + 1))) (SModHom.comp a (P.d n))) hI

lemma I0 {P Q : ProjResolution N} (u v : ChainMap P Q) :
    ∀ x : (P.obj 1).Carrier, (Q.d 0).toFun
      ((Q.obj 1).sub ((Q.obj 1).sub ((u.f 1).toFun x) ((v.f 1).toFun x))
        ((s0 u v).1.toFun ((P.d 0).toFun x))) = (Q.obj 0).zero := by
  intro x
  rw [hom_sub, hom_sub, u.comm_d, v.comm_d, (s0 u v).2]
  exact sub_self _

lemma Isucc {P Q : ProjResolution N} (u v : ChainMap P Q) (n : ℕ)
    (a : SModHom (P.obj n) (Q.obj (n + 1))) (b : SModHom (P.obj (n + 1)) (Q.obj (n + 2)))
    (h : ∀ x, (Q.d (n + 1)).toFun (b.toFun x) =
      (Q.obj (n + 1)).sub
        ((Q.obj (n + 1)).sub ((u.f (n + 1)).toFun x) ((v.f (n + 1)).toFun x))
        (a.toFun ((P.d n).toFun x))) :
    ∀ x : (P.obj (n + 2)).Carrier, (Q.d (n + 1)).toFun
      ((Q.obj (n + 2)).sub
        ((Q.obj (n + 2)).sub ((u.f (n + 2)).toFun x) ((v.f (n + 2)).toFun x))
        (b.toFun ((P.d (n + 1)).toFun x))) = (Q.obj (n + 1)).zero := by
  intro x
  rw [hom_sub, hom_sub, u.comm_d, v.comm_d, h, P.d_comp, hom_zero]
  exact sub_sub_zero' _ _

def seqS {P Q : ProjResolution N} (u v : ChainMap P Q) : (n : ℕ) → HSt u v n
  | 0 => ⟨(s0 u v).1, (nextS u v 0 (s0 u v).1 (I0 u v)).1, (nextS u v 0 (s0 u v).1 (I0 u v)).2⟩
  | n + 1 => ⟨(seqS u v n).b,
      (nextS u v (n + 1) (seqS u v n).b
        (Isucc u v n (seqS u v n).a (seqS u v n).b (seqS u v n).h)).1,
      (nextS u v (n + 1) (seqS u v n).b
        (Isucc u v n (seqS u v n).a (seqS u v n).b (seqS u v n).h)).2⟩

def htpy {P Q : ProjResolution N} (u v : ChainMap P Q) : ChainHomotopy u v where
  s := fun n => (seqS u v n).a
  htpy_zero := fun x => ((s0 u v).2 x).symm
  htpy_succ := fun n x => by
    have := (seqS u v n).h x
    show _ = (Q.obj (n + 1)).add ((Q.d (n + 1)).toFun ((seqS u v n).b.toFun x)) _
    rw [this]
    exact (sub_add_cancel _ _).symm

lemma pull_rel {P : ProjResolution N} (u : ChainMap P P)
    (H : ChainHomotopy u (ChainMap.id P)) (M : SMod S) :
    ∀ (n : ℕ) (φ : ResCocycle P M n), ResCohomRel P M n (pullCocycle u M n φ) φ := by
  intro n
  cases n with
  | zero =>
    intro φ x
    show φ.1.toFun ((u.f 0).toFun x) = φ.1.toFun x
    have h := congrArg φ.1.toFun (H.htpy_zero x)
    rw [hom_sub, φ.2] at h
    exact sub_eq_zero.1 h
  | succ k =>
    intro φ
    refine ⟨SModHom.comp φ.1 (H.s k), fun x => ?_⟩
    show M.sub (φ.1.toFun ((u.f (k + 1)).toFun x)) (φ.1.toFun x) =
      φ.1.toFun ((H.s k).toFun ((P.d k).toFun x))
    have h := congrArg φ.1.toFun (H.htpy_succ k x)
    rw [hom_sub, φ.1.map_add, φ.2, M.zero_add] at h
    exact h

lemma part1 (P Q : ProjResolution N) :
    ∃ (f : ChainMap P Q) (g : ChainMap Q P),
      Nonempty (ChainHomotopy (ChainMap.comp g f) (ChainMap.id P)) ∧
      Nonempty (ChainHomotopy (ChainMap.comp f g) (ChainMap.id Q)) :=
  ⟨cmap P Q, cmap Q P, ⟨htpy _ _⟩, ⟨htpy _ _⟩⟩

lemma part2 (P Q : ProjResolution N) (M : SMod S) :
    ∃ f : ChainMap P Q, ∀ n : Nat,
      ∃ e : ResExt Q M n ≃ ResExt P M n, ∀ q, e q = inducedExtMap f M n q := by
  refine ⟨cmap P Q, fun n => ⟨⟨inducedExtMap (cmap P Q) M n, inducedExtMap (cmap Q P) M n,
    ?_, ?_⟩, fun q => rfl⟩⟩
  · intro q
    revert q
    refine Quot.ind (fun φ => ?_)
    exact Quot.sound (pull_rel (ChainMap.comp (cmap P Q) (cmap Q P)) (htpy _ _) M n φ)
  · intro q
    revert q
    refine Quot.ind (fun φ => ?_)
    exact Quot.sound (pull_rel (ChainMap.comp (cmap Q P) (cmap P Q)) (htpy _ _) M n φ)

section bimod
variable {A : OMA.S_mo_168056.Ring}

instance instZeroB (M : Bimod A) : Zero M.Carrier := ⟨M.zero⟩
instance instAddB (M : Bimod A) : Add M.Carrier := ⟨M.add⟩
instance instNegB (M : Bimod A) : Neg M.Carrier := ⟨M.neg⟩

instance instACGB (M : Bimod A) : AddCommGroup M.Carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub := fun a b => M.add a (M.neg b)
  sub_eq_add_neg := fun _ _ => rfl
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := M.add_left_neg

lemma lact_sub (M : Bimod A) (a : A.Carrier) (x y : M.Carrier) :
    M.lact a (x - y) = M.lact a x - M.lact a y :=
  map_sub (AddMonoidHom.mk' (M.lact a) (M.lact_add a)) x y

lemma ract_sub (M : Bimod A) (x y : M.Carrier) (b : A.Carrier) :
    M.ract (x - y) b = M.ract x b - M.ract y b :=
  map_sub (AddMonoidHom.mk' (fun z => M.ract z b) (fun x y => M.ract_add x y b)) x y

def toDer (M : Bimod A) (f : HochCocycle1 M) : Derivation M where
  toHochCochain1 := f.1
  leibniz := fun a b => by
    have h : (M.lact a (f.1.toFun b) - f.1.toFun (A.mul a b)) + M.ract (f.1.toFun a) b = 0 :=
      f.2 a b
    have h2 : M.lact a (f.1.toFun b) + M.ract (f.1.toFun a) b - f.1.toFun (A.mul a b) = 0 := by
      rw [← h]; abel
    exact (sub_eq_zero.1 h2).symm

lemma part3 (M : Bimod A) :
    (∀ (m : M.Carrier) (a b : A.Carrier), hochD1 M (hochD0 M m) a b = M.zero) ∧
    (∃ e0 : HochCocycle0 M ≃ BimodInvariants M, ∀ m, e0 m = hh0ToInv M m) ∧
    (∃ e1 : OutDer M ≃ HH1 M, ∀ q, e1 q = outDerToHH1 M q) := by
  refine ⟨fun m a b => ?_,
    ⟨⟨hh0ToInv M, fun m => ⟨m.1, fun a => ?_⟩, fun m => rfl, fun m => rfl⟩, fun m => rfl⟩,
    ⟨⟨outDerToHH1 M, Quot.lift (fun f => Quot.mk _ (toDer M f)) (fun f g h => Quot.sound h),
      ?_, ?_⟩, fun q => rfl⟩⟩
  · show (M.lact a (M.lact b m - M.ract m b) - (M.lact (A.mul a b) m - M.ract m (A.mul a b)))
      + M.ract (M.lact a m - M.ract m a) b = 0
    rw [lact_sub, ract_sub, M.mul_lact, M.mul_ract, M.bimod_assoc]
    abel
  · show M.lact a m.1 - M.ract m.1 a = 0
    rw [m.2 a]
    exact sub_self _
  · intro q
    revert q
    refine Quot.ind (fun d => ?_)
    rfl
  · intro q
    revert q
    refine Quot.ind (fun f => ?_)
    rfl

end bimod

lemma part4a : outDerToHH1 dualNumBimod (Quot.mk _ epsDer) ≠
    outDerToHH1 dualNumBimod (Quot.mk _ zeroEpsDer) := by
  have hF : ∀ f g : HochCocycle1 dualNumBimod, HochCohom1 dualNumBimod f g →
      f.1.toFun (0, 1) = g.1.toFun (0, 1) := by
    rintro f g ⟨m, hm⟩
    have key := hm (0, 1)
    have h1 : (f.1.toFun (0, 1)).1 + -(g.1.toFun (0, 1)).1 = 0 * m.1 + -(m.1 * 0) :=
      congrArg Prod.fst key
    have h2 : (f.1.toFun (0, 1)).2 + -(g.1.toFun (0, 1)).2
        = (0 * m.2 + 1 * m.1) + -(m.1 * 1 + m.2 * 0) := congrArg Prod.snd key
    exact Prod.ext (by omega) (by omega)
  intro heq
  have h3 : ((0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ)) :=
    congrArg (Quot.lift (fun f : HochCocycle1 dualNumBimod => f.1.toFun (0, 1)) hF) heq
  exact absurd (congrArg Prod.snd h3) (by decide)

lemma part4b : ¬ ∃ s : dualNumBimod.Carrier → dualNumEnvBimod.Carrier,
    (∀ a x, s (dualNumBimod.lact a x) = dualNumEnvBimod.lact a (s x)) ∧
    (∀ x b, s (dualNumBimod.ract x b) = dualNumEnvBimod.ract (s x) b) ∧
    (∀ x, dualNumMult (s x) = x) := by
  rintro ⟨s, hl, hr, hμ⟩
  have e : dualNumEnvBimod.lact (0, 1) (s (1, 0)) = dualNumEnvBimod.ract (s (1, 0)) (0, 1) :=
    (hl (0, 1) (1, 0)).symm.trans (hr (1, 0) (0, 1))
  have c : (0 : ℤ) * (s (1, 0)).1.2 = (s (1, 0)).1.1 * 1 + (s (1, 0)).1.2 * 0 :=
    congrArg (fun y => y.1.2) e
  have d : (s (1, 0)).1.1 = 1 := congrArg Prod.fst (hμ (1, 0))
  omega

end OMA.P_mo_168056

/-- Comparison maps and homotopies are built degree by degree from projectivity applied to the kernel modules (with the given exactness sections); homotopic pullbacks agree on cocycles, giving the Ext equivalence; the low-degree Hochschild identities are direct, and the dual-number witnesses are explicit integer computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_168056.main :=
  ⟨fun _ _ P Q => OMA.P_mo_168056.part1 P Q,
   fun _ _ P Q M => OMA.P_mo_168056.part2 P Q M,
   fun _ M => OMA.P_mo_168056.part3 M,
   OMA.P_mo_168056.part4a, OMA.P_mo_168056.part4b⟩
