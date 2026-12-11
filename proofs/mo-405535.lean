import OMAStatements.S_mo_405535
import Mathlib


namespace OMA.P405535
open OMA.S_mo_405535

section Gpd
variable {G : SmallGroupoid}

@[simp] lemma d₀_id' (a : G.G₀) : G.d₀ (G.id a) = a := G.d₀_id a
@[simp] lemma d₁_id' (a : G.G₀) : G.d₁ (G.id a) = a := G.d₁_id a
@[simp] lemma d₀_comp' (h g : G.G₁) (e : G.d₀ h = G.d₁ g) : G.d₀ (G.comp h g e) = G.d₀ g :=
  G.d₀_comp h g e
@[simp] lemma d₁_comp' (h g : G.G₁) (e : G.d₀ h = G.d₁ g) : G.d₁ (G.comp h g e) = G.d₁ h :=
  G.d₁_comp h g e
@[simp] lemma d₀_inv' (g : G.G₁) : G.d₀ (G.inv g) = G.d₁ g := G.d₀_inv g
@[simp] lemma d₁_inv' (g : G.G₁) : G.d₁ (G.inv g) = G.d₀ g := G.d₁_inv g

lemma comp_congr {a a' b b' : G.G₁} (ha : a = a') (hb : b = b') (e : G.d₀ a = G.d₁ b)
    (e' : G.d₀ a' = G.d₁ b') : G.comp a b e = G.comp a' b' e' := by
  subst ha; subst hb; rfl

lemma comp_id_right' (g : G.G₁) {a : G.G₀} (ha : a = G.d₀ g) (e : G.d₀ g = G.d₁ (G.id a)) :
    G.comp g (G.id a) e = g := by
  subst ha; exact G.comp_id_right g

lemma comp_id_left' (g : G.G₁) {a : G.G₀} (ha : a = G.d₁ g) (e : G.d₀ (G.id a) = G.d₁ g) :
    G.comp (G.id a) g e = g := by
  subst ha; exact G.comp_id_left g

lemma inv_unique {x k : G.G₁} (e : G.d₀ x = G.d₁ k) (h : G.comp x k e = G.id (G.d₀ k)) :
    x = G.inv k := by
  calc x = G.comp x (G.id (G.d₁ k)) (by simp [e]) := (comp_id_right' x e.symm _).symm
    _ = G.comp x (G.comp k (G.inv k) (by simp)) (by simp [e]) :=
        comp_congr rfl (G.comp_inv_right k).symm _ _
    _ = G.comp (G.comp x k e) (G.inv k) (by simp) := (G.comp_assoc x k (G.inv k) e _).symm
    _ = G.comp (G.id (G.d₀ k)) (G.inv k) (by simp) := comp_congr h rfl _ _
    _ = G.inv k := comp_id_left' _ (by simp) _

lemma inv_inv' (g : G.G₁) : G.inv (G.inv g) = g := by
  refine (inv_unique (x := g) (k := G.inv g) (by simp) ?_).symm
  exact (G.comp_inv_right g).trans (congrArg G.id (G.d₀_inv g).symm)

lemma inv_id' (a : G.G₀) : G.inv (G.id a) = G.id a := by
  refine (inv_unique (x := G.id a) (k := G.id a) (by simp) ?_).symm
  exact (comp_id_left' _ (by simp) _).trans (congrArg G.id (G.d₀_id a).symm)

lemma inv_comp' (a b : G.G₁) (e : G.d₀ a = G.d₁ b) :
    G.inv (G.comp a b e) = G.comp (G.inv b) (G.inv a) (by simp [e]) := by
  refine (inv_unique (by simp) ?_).symm
  calc G.comp (G.comp (G.inv b) (G.inv a) (by simp [e])) (G.comp a b e) (by simp)
      = G.comp (G.inv b) (G.comp (G.inv a) (G.comp a b e) (by simp)) (by simp [e]) :=
        G.comp_assoc _ _ _ _ _
    _ = G.comp (G.inv b) (G.comp (G.comp (G.inv a) a (by simp)) b (by simp [e])) (by simp [e]) :=
        comp_congr rfl (G.comp_assoc _ _ _ _ _).symm _ _
    _ = G.comp (G.inv b) (G.comp (G.id (G.d₀ a)) b (by simp [e])) (by simp [e]) :=
        comp_congr rfl (comp_congr (G.comp_inv_left a) rfl _ _) _ _
    _ = G.comp (G.inv b) b (by simp) := comp_congr rfl (comp_id_left' b e _) _ _
    _ = G.id (G.d₀ b) := G.comp_inv_left b
    _ = G.id (G.d₀ (G.comp a b e)) := by simp

lemma act_congr (Y : GAction G) {a b : G.G₁} (h : a = b) (y : Y.carrier)
    (ha : Y.proj y = G.d₀ a) (hb : Y.proj y = G.d₀ b) : Y.act a y ha = Y.act b y hb := by
  subst h; rfl

lemma act_id' (Y : GAction G) (y : Y.carrier) {a : G.G₀} (ha : Y.proj y = a)
    (h : Y.proj y = G.d₀ (G.id a)) : Y.act (G.id a) y h = y := by
  subst ha; exact Y.act_id y

lemma act_act (Y : GAction G) (h g : G.G₁) (x : Y.carrier) (hx : Y.proj x = G.d₀ g)
    (h2 : Y.proj (Y.act g x hx) = G.d₀ h) :
    Y.act h (Y.act g x hx) h2 =
      Y.act (G.comp h g (h2.symm.trans (Y.proj_act g x hx)))
        x (hx.trans (G.d₀_comp _ _ _).symm) :=
  (Y.act_comp h g x _ hx).symm

lemma gHom_ext {X Y : GAction G} {Φ Ψ : GActionHom X Y} (h : ∀ p, Φ.toFun p = Ψ.toFun p) :
    Φ = Ψ := by
  obtain ⟨⟨f, hf⟩, hfa⟩ := Φ
  obtain ⟨⟨g, hg⟩, hga⟩ := Ψ
  have : f = g := funext h
  subst this
  rfl

lemma bHom_ext {A : Type} {X Y : BundleOver A} {Φ Ψ : BundleHom X Y}
    (h : ∀ p, Φ.toFun p = Ψ.toFun p) : Φ = Ψ := by
  obtain ⟨f, hf⟩ := Φ
  obtain ⟨g, hg⟩ := Ψ
  have : f = g := funext h
  subst this
  rfl

lemma sigma_eq {X : BundleOver G.G₀} {a b : G.G₀} (e : a = b) (s₁ : DirectImageFiber G X a)
    (s₂ : DirectImageFiber G X b)
    (h : ∀ g (hg₁ : G.d₁ g = a) (hg₂ : G.d₁ g = b), s₁.1 ⟨g, hg₁⟩ = s₂.1 ⟨g, hg₂⟩) :
    (⟨a, s₁⟩ : Sigma (DirectImageFiber G X)) = ⟨b, s₂⟩ := by
  subst e
  congr 1
  apply Subtype.ext
  funext g
  exact h g.1 g.2 g.2

lemma sec_id_congr {X : BundleOver G.G₀} {p q : Sigma (DirectImageFiber G X)} (h : p = q) :
    p.2.1 ⟨G.id p.1, G.d₁_id _⟩ = q.2.1 ⟨G.id q.1, G.d₁_id _⟩ := by
  subst h; rfl

/-! Left adjoint -/

def toFunL (X : BundleOver G.G₀) (Y : GAction G) (Φ : GActionHom (piLowerShriek G X) Y) :
    BundleHom X (piStar G Y) :=
  ⟨fun x => Φ.toFun ⟨(G.id (X.proj x), x), (G.d₀_id _).symm⟩,
    fun x => (Φ.proj_comp _).trans (G.d₁_id _)⟩

def invFunL (X : BundleOver G.G₀) (Y : GAction G) (u : BundleHom X (piStar G Y)) :
    GActionHom (piLowerShriek G X) Y :=
  { toFun := fun p => Y.act p.1.1 (u.toFun p.1.2) ((u.proj_comp _).trans p.2)
    proj_comp := fun p => Y.proj_act _ _ _
    map_act := fun h p hp => Y.act_comp h p.1.1 (u.toFun p.1.2) hp.symm _ }

def eL (X : BundleOver G.G₀) (Y : GAction G) :
    GActionHom (piLowerShriek G X) Y ≃ BundleHom X (piStar G Y) where
  toFun := toFunL X Y
  invFun := invFunL X Y
  left_inv Φ := by
    apply gHom_ext
    rintro ⟨⟨g, x⟩, hp⟩
    show Y.act g (Φ.toFun ⟨(G.id (X.proj x), x), (G.d₀_id _).symm⟩) _ = _
    have hq : (piLowerShriek G X).proj ⟨(G.id (X.proj x), x), (G.d₀_id _).symm⟩ = G.d₀ g := by
      show G.d₁ (G.id (X.proj x)) = G.d₀ g
      simp [hp]
    rw [← Φ.map_act g _ hq]
    refine congrArg Φ.toFun (Subtype.ext (Prod.ext ?_ rfl))
    exact comp_id_right' g hp _
  right_inv u := by
    apply bHom_ext
    intro x
    exact act_id' Y (u.toFun x) (u.proj_comp x) _

/-! Right adjoint -/

def toFunR (Y : GAction G) (X : BundleOver G.G₀) (Ψ : GActionHom Y (piLowerStar G X)) :
    BundleHom (piStar G Y) X :=
  ⟨fun y => (Ψ.toFun y).2.1 ⟨G.id (Ψ.toFun y).1, G.d₁_id _⟩,
    fun y => ((Ψ.toFun y).2.2 _).trans ((G.d₀_id _).trans (Ψ.proj_comp y))⟩

def invFunR (Y : GAction G) (X : BundleOver G.G₀) (u : BundleHom (piStar G Y) X) :
    GActionHom Y (piLowerStar G X) :=
  { toFun := fun y => ⟨Y.proj y,
      ⟨fun g => u.toFun (Y.act (G.inv g.1) y (g.2.symm.trans (G.d₀_inv g.1).symm)),
        fun g => (u.proj_comp _).trans ((Y.proj_act _ _ _).trans (G.d₁_inv g.1))⟩⟩
    proj_comp := fun y => rfl
    map_act := fun h y hy => by
      refine sigma_eq (Y.proj_act h y hy) _ _ (fun g hg₁ hg₂ => ?_)
      show u.toFun _ = u.toFun _
      refine congrArg u.toFun ?_
      rw [act_act]
      apply act_congr
      rw [inv_comp']
      exact comp_congr rfl (inv_inv' h).symm _ _ }

def eR (Y : GAction G) (X : BundleOver G.G₀) :
    GActionHom Y (piLowerStar G X) ≃ BundleHom (piStar G Y) X where
  toFun := toFunR Y X
  invFun := invFunR Y X
  left_inv Ψ := by
    apply gHom_ext
    intro y
    show (⟨Y.proj y, _⟩ : Sigma (DirectImageFiber G X)) = Ψ.toFun y
    rw [show Ψ.toFun y = ⟨(Ψ.toFun y).1, (Ψ.toFun y).2⟩ from rfl]
    refine sigma_eq (Ψ.proj_comp y).symm _ _ (fun g hg₁ hg₂ => ?_)
    show (Ψ.toFun (Y.act (G.inv g) y _)).2.1 ⟨G.id (Ψ.toFun (Y.act (G.inv g) y _)).1, _⟩ = _
    rw [sec_id_congr (Ψ.map_act (G.inv g) y _)]
    show (Ψ.toFun y).2.1 ⟨_, _⟩ = (Ψ.toFun y).2.1 ⟨g, hg₂⟩
    refine congrArg (Ψ.toFun y).2.1 (Subtype.ext ?_)
    show G.comp (G.inv (G.inv g)) (G.id (G.d₁ (G.inv g))) _ = g
    exact (comp_congr (inv_inv' g) rfl _ (by simp)).trans (comp_id_right' g (by simp) _)
  right_inv u := by
    apply bHom_ext
    intro y
    show u.toFun (Y.act (G.inv (G.id (Y.proj y))) y _) = u.toFun y
    refine congrArg u.toFun ?_
    exact (act_congr Y (inv_id' _) y _ (G.d₀_id _).symm).trans (Y.act_id y)

end Gpd

/-! Topological groups -/

section Top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def invFunT (Y : ContGSet G) (X : Type) (φ : piStarTop G Y → X) :
    ContGSetHom G Y (piLowerStarTop G X) :=
  { toFun := fun y => ⟨fun g => φ (Y.smul g⁻¹ y), by
      rw [isOpen_iff_mem_nhds]
      intro h hh
      have hopen : IsOpen ((fun k : G => h⁻¹ * k) ⁻¹' { k : G | Y.smul k y = y }) :=
        (Y.isOpen_stab y).preimage (continuous_const.mul continuous_id)
      refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
      · show Y.smul (h⁻¹ * h) y = y
        rw [inv_mul_cancel, Y.one_smul]
      · intro k hk g
        have hk' : Y.smul (h⁻¹ * k) y = y := hk
        have h2 : φ (Y.smul (h⁻¹ * g)⁻¹ y) = φ (Y.smul g⁻¹ y) := hh g
        show φ (Y.smul (k⁻¹ * g)⁻¹ y) = φ (Y.smul g⁻¹ y)
        rw [← h2]
        congr 1
        have : (k⁻¹ * g)⁻¹ = (h⁻¹ * g)⁻¹ * (h⁻¹ * k) := by group
        rw [this, Y.mul_smul, hk']⟩
    map_smul := fun h y => by
      apply Subtype.ext
      funext g
      show φ (Y.smul g⁻¹ (Y.smul h y)) = φ (Y.smul (h⁻¹ * g)⁻¹ y)
      rw [← Y.mul_smul]
      congr 2
      group }

def eT (Y : ContGSet G) (X : Type) :
    ContGSetHom G Y (piLowerStarTop G X) ≃ (piStarTop G Y → X) where
  toFun Ψ := fun y => (Ψ.toFun y).1 1
  invFun := invFunT Y X
  left_inv Ψ := by
    obtain ⟨f, hf⟩ := Ψ
    show ContGSetHom.mk _ _ = ContGSetHom.mk _ _
    congr 1
    funext y
    apply Subtype.ext
    funext g
    show (f (Y.smul g⁻¹ y)).1 1 = (f y).1 g
    rw [hf]
    show (f y).1 ((g⁻¹)⁻¹ * 1) = (f y).1 g
    rw [inv_inv, mul_one]
  right_inv φ := by
    funext y
    exact congrArg φ ((congrArg (fun g => Y.smul g y) inv_one).trans (Y.one_smul y))

end Top

abbrev G2 := ℕ → Multiplicative (ZMod 2)

def emptyG : ContGSet G2 where
  carrier := Empty
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  isOpen_stab y := y.elim

def coordG (j : ℕ) : ContGSet G2 where
  carrier := Multiplicative (ZMod 2)
  smul g y := g j * y
  one_smul _ := by simp
  mul_smul _ _ _ := by simp [mul_assoc]
  isOpen_stab y := by
    have : { g : G2 | g j * y = y } = (fun g : G2 => g j) ⁻¹' {1} := by
      ext g
      simp
    rw [this]
    exact (isOpen_discrete _).preimage (continuous_apply j)

lemma noLeft : ¬ ∃ (L : Type → ContGSet G2),
    ∀ (X : Type) (Y : ContGSet G2), Nonempty (ContGSetHom G2 (L X) Y ≃ (X → piStarTop G2 Y)) := by
  rintro ⟨L, hL⟩
  obtain ⟨e0⟩ := hL Unit emptyG
  have hne : Nonempty (L Unit).carrier := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    exact (e0 ⟨fun y => (IsEmpty.false y).elim, fun _ y => (IsEmpty.false y).elim⟩ ()).elim
  obtain ⟨y0⟩ := hne
  have hstab := (L Unit).isOpen_stab y0
  rw [isOpen_pi_iff] at hstab
  obtain ⟨I, u, hu, hsub⟩ := hstab 1 ((L Unit).one_smul y0)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  let e : G2 := fun i => if i = j then Multiplicative.ofAdd 1 else 1
  have he : (L Unit).smul e y0 = y0 := by
    apply hsub
    intro a ha
    have hne : a ≠ j := fun h => hj (h ▸ ha)
    show (if a = j then Multiplicative.ofAdd (1 : ZMod 2) else 1) ∈ u a
    rw [if_neg hne]
    exact (hu a ha).2
  obtain ⟨e1⟩ := hL Unit (coordG j)
  let Φ := e1.symm (fun _ => (1 : Multiplicative (ZMod 2)))
  have h1 := Φ.map_smul e y0
  rw [he] at h1
  have key : ∀ z : Multiplicative (ZMod 2), z = e j * z → e j = 1 :=
    fun z hz => mul_right_cancel (hz.symm.trans (one_mul z).symm)
  have h2 : e j = 1 := key (Φ.toFun y0) h1
  have h3 : e j = Multiplicative.ofAdd (1 : ZMod 2) := if_pos rfl
  rw [h3] at h2
  exact absurd h2 (by decide)

end OMA.P405535

open OMA.S_mo_405535 OMA.P405535 in
/-- Explicit units/counits: `(π_G)_!` via identity arrows and the action, `(π_G)_*` via
sections at identities and `s(g) = u(g⁻¹·y)`, the topological right adjoint via `y ↦ (g ↦ φ(g⁻¹y))`;
for `G = (ℤ/2)^ℕ` a left adjoint at `1` would give a point fixed by an open subgroup, which
cannot map equivariantly to a coordinate-translation set. -/
theorem OMA.solution : type_of% @OMA.S_mo_405535.main := by
  refine ⟨fun G => ⟨⟨eL, fun u Y Φ x => ?_, fun X Y₁ Y₂ v Φ x => rfl⟩,
    ⟨eR, fun v X Ψ y => rfl, fun Y X₁ X₂ u Ψ y => rfl⟩⟩,
    fun G _ _ _ => ⟨eT, fun v X Ψ y => rfl, fun Y X₁ X₂ u Ψ y => rfl⟩,
    ⟨G2, inferInstance, inferInstance, inferInstance, noLeft⟩⟩
  show Φ.toFun _ = Φ.toFun _
  exact congrArg Φ.toFun (Subtype.ext (Prod.ext (congrArg G.id (u.proj_comp x).symm) rfl))
