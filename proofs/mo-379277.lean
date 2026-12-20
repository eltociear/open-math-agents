import OMAStatements.S_mo_379277
import Mathlib

namespace OMA.S_mo_379277

universe w

theorem isoRel_equiv (C : Groupoid.{w}) : Equivalence (IsoRel C) :=
  ⟨fun X => ⟨C.id X⟩, fun ⟨f⟩ => ⟨C.inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨C.comp f g⟩⟩

theorem quot_eq {C : Groupoid.{w}} {X Y : C.Obj}
    (h : Quot.mk (IsoRel C) X = Quot.mk (IsoRel C) Y) : Nonempty (C.Hom X Y) :=
  (isoRel_equiv C).eqvGen_iff.1 (Quot.eqvGen_exact h)

theorem map_inv' {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D) {X Y : C.Obj}
    (f : C.Hom X Y) : F.map (C.inv f) = D.inv (F.map f) := by
  have h : D.comp (F.map f) (F.map (C.inv f)) = D.id _ := by
    rw [← F.map_comp, C.comp_inv, F.map_id]
  calc F.map (C.inv f) = D.comp (D.id _) (F.map (C.inv f)) := (D.id_comp _).symm
    _ = D.comp (D.comp (D.inv (F.map f)) (F.map f)) (F.map (C.inv f)) := by rw [D.inv_comp]
    _ = D.comp (D.inv (F.map f)) (D.comp (F.map f) (F.map (C.inv f))) := D.comp_assoc _ _ _
    _ = D.inv (F.map f) := by rw [h, D.comp_id]

theorem part1 {C : Groupoid.{u}} {D : Groupoid.{v}} (F : GrpoidFunctor C D) :
    IsEquivFunctor F ↔
      (Bijective (pi0Map F) ∧ ∀ X : C.Obj, Bijective (fun (α : C.Hom X X) => F.map α)) := by
  constructor
  · rintro ⟨hff, hes⟩
    refine ⟨⟨?_, ?_⟩, fun X => ⟨?_, ?_⟩⟩
    · intro a b h
      obtain ⟨X, rfl⟩ := Quot.exists_rep a
      obtain ⟨Y, rfl⟩ := Quot.exists_rep b
      have h' : Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) (F.obj Y) := h
      obtain ⟨g⟩ := quot_eq h'
      obtain ⟨f, -, -⟩ := hff _ _ g
      exact Quot.sound ⟨f⟩
    · intro b
      obtain ⟨Y, rfl⟩ := Quot.exists_rep b
      obtain ⟨X, ⟨g⟩⟩ := hes Y
      exact ⟨Quot.mk _ X, Quot.sound ⟨g⟩⟩
    · intro a b h
      obtain ⟨f, -, hu⟩ := hff X X (F.map a)
      exact (hu a rfl).trans (hu b h.symm).symm
    · intro g
      obtain ⟨f, hf, -⟩ := hff X X g
      exact ⟨f, hf⟩
  · rintro ⟨⟨hinj, hsurj⟩, haut⟩
    refine ⟨fun X Y g => ?_, fun Y => ?_⟩
    · have hq : pi0Map F (Quot.mk _ X) = pi0Map F (Quot.mk _ Y) := Quot.sound ⟨g⟩
      obtain ⟨h⟩ := quot_eq (hinj _ _ hq)
      obtain ⟨α, hα⟩ := (haut X).2 (D.comp g (D.inv (F.map h)))
      have hα' : F.map α = D.comp g (D.inv (F.map h)) := hα
      refine ⟨C.comp α h, ?_, fun f' hf' => ?_⟩
      · rw [F.map_comp, hα', D.comp_assoc, D.inv_comp, D.comp_id]
      · have h1 : F.map (C.comp f' (C.inv h)) = F.map α := by
          rw [F.map_comp, hf', map_inv', hα']
        have h2 : C.comp f' (C.inv h) = α := (haut X).1 _ _ h1
        rw [← h2, C.comp_assoc, C.inv_comp, C.comp_id]
    · obtain ⟨a, ha⟩ := hsurj (Quot.mk _ Y)
      obtain ⟨X, rfl⟩ := Quot.exists_rep a
      have ha' : Quot.mk (IsoRel D) (F.obj X) = Quot.mk (IsoRel D) Y := ha
      exact ⟨X, quot_eq ha'⟩

section bundles
variable {G : Grp.{u}} {M : Groupoid.{u}}

theorem homext {P Q : PBun G M} {f g : PBunHom P Q} (h : ∀ x p, f.map x p = g.map x p) :
    f = g := by
  cases f; cases g
  simp only [PBunHom.mk.injEq]
  funext x p
  exact h x p

theorem isoext {P Q : PBun G M} {φ ψ : PBunIso P Q}
    (h : ∀ x p, φ.toFun.map x p = ψ.toFun.map x p) : φ = ψ := by
  have h2 : ∀ x q, φ.invFun.map x q = ψ.invFun.map x q := by
    intro x q
    calc φ.invFun.map x q = φ.invFun.map x (ψ.toFun.map x (ψ.invFun.map x q)) := by
          rw [ψ.right_inv]
      _ = φ.invFun.map x (φ.toFun.map x (ψ.invFun.map x q)) := by rw [h]
      _ = ψ.invFun.map x q := φ.left_inv _ _
  have e1 := homext h
  have e2 := homext h2
  cases φ; cases ψ
  simp only [PBunIso.mk.injEq]
  exact ⟨e1, e2⟩

theorem pb_map {f f' : ClassifyingFun G M} (φ : PBunIso (pullbackPBun f) (pullbackPBun f'))
    (x : M.Obj) (p : G.Carrier) : φ.toFun.map x p = G.mul (φ.toFun.map x G.one) p := by
  have e := φ.toFun.equivar x G.one p
  change φ.toFun.map x (G.mul G.one p) = G.mul (φ.toFun.map x G.one) p at e
  rw [G.one_mul] at e
  exact e

theorem pb_nat {f f' : ClassifyingFun G M} (φ : PBunIso (pullbackPBun f) (pullbackPBun f'))
    {x y : M.Obj} (γ : M.Hom x y) :
    G.mul (φ.toFun.map y G.one) (f.map γ) = G.mul (f'.map γ) (φ.toFun.map x G.one) := by
  have e1 := φ.toFun.equivar y G.one (f.map γ)
  have e2 := φ.toFun.comm_trans γ G.one
  change φ.toFun.map y (G.mul G.one (f.map γ)) = G.mul (φ.toFun.map y G.one) (f.map γ) at e1
  change φ.toFun.map y (G.mul (f.map γ) G.one) = G.mul (f'.map γ) (φ.toFun.map x G.one) at e2
  rw [G.one_mul] at e1
  rw [G.mul_one] at e2
  rw [← e1, e2]

end bundles

theorem part2 (G : Grp.{u}) (M : Groupoid.{u}) : IsEquivFunctor (pullbackFunctor G M) := by
  refine ⟨fun f f' g => ?_, fun P => ?_⟩
  · let φ : PBunIso (pullbackPBun f) (pullbackPBun f') := ULift.down g
    let η : ClassifyingHom f f' := ⟨fun x => φ.toFun.map x G.one, fun γ => pb_nat φ γ⟩
    refine ⟨η, ?_, fun η' hη' => ?_⟩
    · apply ULift.ext
      apply isoext
      intro x p
      show G.mul (φ.toFun.map x G.one) p = φ.toFun.map x p
      exact (pb_map φ x p).symm
    · obtain ⟨a, hnat⟩ := η'
      have ha : ∀ x, a x = φ.toFun.map x G.one := by
        intro x
        have := congrArg (fun ψ => (ULift.down ψ).toFun.map x G.one) hη'
        change G.mul (a x) G.one = φ.toFun.map x G.one at this
        rw [G.mul_one] at this
        exact this
      have : a = η.atObj := funext ha
      subst this
      rfl
  · change PBun G M at P
    classical
    let s : (x : M.Obj) → (P.fiber x).Carrier := fun x => Classical.choice (P.fiber x).nonempty
    let dv : (x : M.Obj) → (P.fiber x).Carrier → (P.fiber x).Carrier → G.Carrier :=
      fun x p q => Classical.choose ((P.fiber x).free_trans p q)
    have dv_spec : ∀ x p q, (P.fiber x).act p (dv x p q) = q := fun x p q =>
      (Classical.choose_spec ((P.fiber x).free_trans p q)).1
    have dv_uniq : ∀ x p q g, (P.fiber x).act p g = q → g = dv x p q := fun x p q g h =>
      (Classical.choose_spec ((P.fiber x).free_trans p q)).2 g h
    let fm : {x y : M.Obj} → M.Hom x y → G.Carrier := fun {x y} γ => dv y (s y) (P.trans γ (s x))
    have fid : ∀ x, fm (M.id x) = G.one := by
      intro x
      symm
      apply dv_uniq
      rw [(P.fiber x).act_one, P.trans_id]
    have fcomp : ∀ {x y z} (γ₁ : M.Hom x y) (γ₂ : M.Hom y z),
        fm (M.comp γ₁ γ₂) = G.mul (fm γ₂) (fm γ₁) := by
      intro x y z γ₁ γ₂
      symm
      apply dv_uniq
      rw [← (P.fiber z).act_mul, dv_spec, ← P.trans_act, dv_spec, P.trans_comp]
    let f : ClassifyingFun G M := ⟨fm, fid, fcomp⟩
    refine ⟨f, ⟨ULift.up ⟨⟨fun x g => (P.fiber x).act (s x) g, ?_, ?_⟩,
      ⟨fun x q => dv x (s x) q, ?_, ?_⟩, ?_, ?_⟩⟩⟩
    · intro x p g
      exact ((P.fiber x).act_mul (s x) p g).symm
    · rintro x y γ (p : G.Carrier)
      show (P.fiber y).act (s y) (G.mul (fm γ) p) = P.trans γ ((P.fiber x).act (s x) p)
      rw [← (P.fiber y).act_mul, dv_spec, P.trans_act]
    · rintro x (q : (P.fiber x).Carrier) (g : G.Carrier)
      show dv x (s x) ((P.fiber x).act q g) = G.mul (dv x (s x) q) g
      symm
      apply dv_uniq
      rw [← (P.fiber x).act_mul, dv_spec]
    · rintro x y γ (q : (P.fiber x).Carrier)
      show dv y (s y) (P.trans γ q) = G.mul (fm γ) (dv x (s x) q)
      symm
      apply dv_uniq
      rw [← (P.fiber y).act_mul, dv_spec, ← P.trans_act, dv_spec]
    · intro x p
      exact (dv_uniq _ _ _ p rfl).symm
    · intro x q
      exact dv_spec _ _ _

def toGroup (G : Grp.{u}) : Group G.Carrier :=
  @Group.ofLeftAxioms G.Carrier ⟨G.mul⟩ ⟨G.inv⟩ ⟨G.one⟩ G.mul_assoc G.one_mul G.inv_mul_cancel

theorem part3 (G : Grp.{u}) (M : Groupoid.{u}) (x₀ : M.Obj)
    (hconn : ∀ x y : M.Obj, Nonempty (M.Hom x y)) (f : ClassifyingFun G M) :
    ∃ e : (PBunGrpoid G M).Hom (pullbackPBun f) (pullbackPBun f) → MonodromyCentralizer f x₀,
      Bijective e := by
  letI := toGroup G
  have finv : ∀ {x y} (γ : M.Hom x y), f.map (M.inv γ) = (f.map γ)⁻¹ := by
    intro x y γ
    have h := f.map_comp γ (M.inv γ)
    rw [M.comp_inv, f.map_id] at h
    have h' : f.map (M.inv γ) * f.map γ = 1 := h.symm
    exact eq_inv_of_mul_eq_one_left h'
  refine ⟨fun φ => ⟨(ULift.down φ).toFun.map x₀ G.one, fun γ => pb_nat (ULift.down φ) γ⟩, ?_, ?_⟩
  · intro φ ψ h
    have h0 : (ULift.down φ).toFun.map x₀ G.one = (ULift.down ψ).toFun.map x₀ G.one :=
      congrArg Subtype.val h
    let φx : M.Obj → G.Carrier := fun x => (ULift.down φ).toFun.map x G.one
    let ψx : M.Obj → G.Carrier := fun x => (ULift.down ψ).toFun.map x G.one
    have h0' : φx x₀ = ψx x₀ := h0
    apply ULift.ext
    apply isoext
    rintro x (p : G.Carrier)
    obtain ⟨γ⟩ := hconn x₀ x
    have n1 : φx x * f.map γ = f.map γ * φx x₀ := pb_nat (ULift.down φ) γ
    have n2 : ψx x * f.map γ = f.map γ * ψx x₀ := pb_nat (ULift.down ψ) γ
    have e1 := eq_mul_inv_of_mul_eq n1
    have e2 := eq_mul_inv_of_mul_eq n2
    rw [pb_map (ULift.down φ), pb_map (ULift.down ψ)]
    show φx x * p = ψx x * p
    rw [e1, e2, h0']
  · rintro ⟨c, hc⟩
    have hc' : ∀ γ : M.Hom x₀ x₀, c * f.map γ = f.map γ * c := hc
    let γs : (x : M.Obj) → M.Hom x₀ x := fun x => Classical.choice (hconn x₀ x)
    let ηa : M.Obj → G.Carrier := fun x => f.map (γs x) * c * (f.map (γs x))⁻¹
    have nat : ∀ {x y} (δ : M.Hom x y), G.mul (ηa y) (f.map δ) = G.mul (f.map δ) (ηa x) := by
      intro x y δ
      have key : c * ((f.map (γs y))⁻¹ * f.map δ * f.map (γs x)) =
          ((f.map (γs y))⁻¹ * f.map δ * f.map (γs x)) * c := by
        have := hc' (M.comp (γs x) (M.comp δ (M.inv (γs y))))
        rw [f.map_comp, f.map_comp, finv] at this
        exact this
      show f.map (γs y) * c * (f.map (γs y))⁻¹ * f.map δ =
        f.map δ * (f.map (γs x) * c * (f.map (γs x))⁻¹)
      have e : f.map (γs y) * c * (f.map (γs y))⁻¹ * f.map δ =
          f.map (γs y) * (c * ((f.map (γs y))⁻¹ * f.map δ * f.map (γs x))) *
            (f.map (γs x))⁻¹ := by group
      rw [e, key]
      group
    let η : ClassifyingHom f f := ⟨ηa, nat⟩
    refine ⟨(pullbackFunctor G M).map (C := MapGrpoid G M) η, ?_⟩
    apply Subtype.ext
    show ηa x₀ * G.one = c
    show f.map (γs x₀) * c * (f.map (γs x₀))⁻¹ * 1 = c
    rw [← hc' (γs x₀)]
    group

end OMA.S_mo_379277

open OMA.S_mo_379277 in
/-- Groupoid functors: equivalence iff bijective on components and automorphisms; the pullback functor is fully faithful (isos are left translations by g(1)) and essentially surjective (choose base points, read off monodromy); automorphisms of a pullback bundle on a connected groupoid are determined by the value at the base point, giving the centralizer. -/
theorem OMA.solution : type_of% @OMA.S_mo_379277.main :=
  ⟨fun C D F => part1 F, fun G M => part2 G M, fun G M x₀ hconn f => part3 G M x₀ hconn f⟩
