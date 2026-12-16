import OMAStatements.S_mo_221519
import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

namespace OMA.P_mo_221519
open OMA.S_mo_221519

theorem conj_central {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (h : IsCentralExt ι π) (a : A) (e : E) :
    ι a * e * (ι a)⁻¹ = e := by
  rw [h.2.2.2 a e, mul_inv_cancel_right]

theorem lift_eq {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (h : IsCentralExt ι π) (e1 e2 : E) (he : π e1 = π e2) :
    ∃ a : A, e2 = e1 * ι a := by
  obtain ⟨a, ha⟩ := (h.2.2.1 (e1⁻¹ * e2)).1 (by rw [map_mul, map_inv, he, inv_mul_cancel])
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

theorem indep {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (h : IsCentralExt ι π) (g t : G)
    (eg₁ eg₂ et₁ et₂ : E) (h1 : π eg₁ = g) (h2 : π eg₂ = g) (h3 : π et₁ = t) (h4 : π et₂ = t) :
    eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ = eg₂ * et₂ * eg₂⁻¹ * et₂⁻¹ := by
  obtain ⟨a, rfl⟩ := lift_eq ι π h eg₁ eg₂ (h1.trans h2.symm)
  obtain ⟨b, rfl⟩ := lift_eq ι π h et₁ et₂ (h3.trans h4.symm)
  symm
  calc eg₁ * ι a * (et₁ * ι b) * (eg₁ * ι a)⁻¹ * (et₁ * ι b)⁻¹
      = eg₁ * (ι a * (et₁ * ι b) * (ι a)⁻¹) * eg₁⁻¹ * (ι b)⁻¹ * et₁⁻¹ := by group
    _ = eg₁ * (et₁ * ι b) * eg₁⁻¹ * (ι b)⁻¹ * et₁⁻¹ := by rw [conj_central ι π h a]
    _ = eg₁ * et₁ * (ι b * eg₁⁻¹ * (ι b)⁻¹) * et₁⁻¹ := by group
    _ = eg₁ * et₁ * eg₁⁻¹ * et₁⁻¹ := by rw [conj_central ι π h b]

theorem comm_iff {E : Type*} [Group E] (x y : E) : x * y * x⁻¹ * y⁻¹ = 1 ↔ x * y = y * x := by
  constructor
  · intro h
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h, one_mul]
  · intro h; rw [h]; group

theorem nonsplit {A E G : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (h : IsCentralExt ι π) (g t : G) (hgt : g * t = t * g)
    (eg et : E) (h1 : π eg = g) (h2 : π et = t) (hne : eg * et ≠ et * eg) :
    ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  rintro ⟨s, hs⟩
  apply hne
  rw [← comm_iff, indep ι π h g t eg (s g) et (s t) h1 (hs g) h2 (hs t), comm_iff, ← map_mul,
    hgt, map_mul]

theorem part2 {A E G X : Type*} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (gAct : G → X → X) (eAct : E → X × A → X × A)
    (hc : IsCentralExt ι π) (hb : IsLineBundleAction ι π gAct eAct)
    (x₀ : X) (g t : G) (et : E) (χ₀ χ₁ : A) (hgt : g * t = t * g) (hfix : gAct t x₀ = x₀)
    (het : π et = t) (h0 : (eAct et (x₀, 1)).2 = χ₀) (h1 : (eAct et (gAct g x₀, 1)).2 = χ₁)
    (hne : χ₀ ≠ χ₁) :
    (∀ eg et' : E, π eg = g → π et' = t →
          eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹)) ∧
        ¬ ∃ s : G →* E, ∀ x : G, π (s x) = x := by
  obtain ⟨g1, gmul, e1, emul, efst, esnd, eι⟩ := hb
  have lin : ∀ e x a, eAct e (x, a) = (gAct (π e) x, (eAct e (x, 1)).2 * a) := by
    intro e x a
    refine Prod.ext (efst e x a) ?_
    have := esnd e x 1 a
    rwa [one_mul] at this
  set y := gAct g x₀ with hy
  have yfix : gAct t y = y := by rw [hy, ← gmul, ← hgt, gmul, hfix]
  have ginv : ∀ (u : G) (z : X), gAct u⁻¹ (gAct u z) = z := by
    intro u z; rw [← gmul, inv_mul_cancel, g1]
  have key : ∀ eg : E, π eg = g → eg * et * eg⁻¹ * et⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg heg
    obtain ⟨a, ha⟩ := (hc.2.2.1 (eg * et * eg⁻¹ * et⁻¹)).1
      (by rw [map_mul, map_mul, map_mul, map_inv, map_inv, heg, het, hgt]; group)
    rw [← ha]
    congr 1
    set k1 := (eAct et⁻¹ (y, 1)).2
    set k2 := (eAct eg⁻¹ (y, 1)).2
    set k3 := (eAct eg (x₀, 1)).2
    have s1 : eAct et⁻¹ (y, 1) = (y, k1) := by
      rw [lin, map_inv, het, mul_one]
      congr 1
      conv_lhs => rw [← yfix]
      exact ginv t y
    have s2 : eAct eg⁻¹ (y, k1) = (x₀, k2 * k1) := by
      rw [lin, map_inv, heg]
      congr 1
      exact ginv g x₀
    have s3 : eAct et (x₀, k2 * k1) = (x₀, χ₀ * (k2 * k1)) := by
      rw [lin, het, hfix, h0]
    have s4 : eAct eg (x₀, χ₀ * (k2 * k1)) = (y, k3 * (χ₀ * (k2 * k1))) := by
      rw [lin, heg]
    have r1 : χ₁ * k1 = 1 := by
      have := emul et et⁻¹ (y, 1)
      rw [mul_inv_cancel, e1, s1, lin, het, yfix, h1] at this
      exact (congrArg Prod.snd this).symm
    have r2 : k3 * k2 = 1 := by
      have := emul eg eg⁻¹ (y, 1)
      rw [mul_inv_cancel, e1, lin (eg⁻¹), map_inv, heg, ginv, lin, heg] at this
      have := (congrArg Prod.snd this).symm
      simpa using this
    have := emul (eg * et * eg⁻¹) et⁻¹ (y, 1)
    rw [s1, emul (eg * et) eg⁻¹, s2, emul eg et, s3, s4, ← ha, eι] at this
    have hk := (congrArg Prod.snd this).symm
    simp only [mul_one] at hk
    rw [← hk, eq_mul_inv_iff_mul_eq]
    calc k3 * (χ₀ * (k2 * k1)) * χ₁ = χ₀ * (k3 * k2) * (χ₁ * k1) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = χ₀ := by rw [r1, r2, mul_one, mul_one]
  have all : ∀ eg et' : E, π eg = g → π et' = t → eg * et' * eg⁻¹ * et'⁻¹ = ι (χ₀ * χ₁⁻¹) := by
    intro eg et' heg het'
    rw [← key eg heg]
    exact indep ι π hc g t eg eg et' et heg heg het' het
  refine ⟨all, ?_⟩
  obtain ⟨eg, heg⟩ := hc.2.1 g
  refine nonsplit ι π hc g t hgt eg et heg het ?_
  intro hcomm
  have := (comm_iff eg et).2 hcomm
  rw [all eg et heg het, ← map_one ι] at this
  exact hne (mul_inv_eq_one.1 (hc.1 this))

universe u

structure Lat : Type u where
  m : ℤ
  k : ℤ

instance : Mul Lat.{u} := ⟨fun x y => ⟨x.m + y.m, x.k + y.k⟩⟩
instance : One Lat.{u} := ⟨⟨0, 0⟩⟩
instance : Inv Lat.{u} := ⟨fun x => ⟨-x.m, -x.k⟩⟩

theorem lmul (x y : Lat.{u}) : x * y = ⟨x.m + y.m, x.k + y.k⟩ := rfl
theorem lone : (1 : Lat.{u}) = ⟨0, 0⟩ := rfl
theorem linv (x : Lat.{u}) : x⁻¹ = ⟨-x.m, -x.k⟩ := rfl

instance instGroupLat : Group Lat.{u} :=
  Group.ofLeftAxioms
    (fun a b c => by
      simp only [lmul, Lat.mk.injEq]; constructor <;> ring)
    (fun a => by
      cases a; simp only [lmul, lone, Lat.mk.injEq]; constructor <;> ring)
    (fun a => by
      simp only [lmul, linv, lone, Lat.mk.injEq]; constructor <;> ring)

structure Heis (A : Type u) (c : A) : Type u where
  a : A
  m : ℤ
  k : ℤ

section
variable {A : Type u} [CommGroup A] {c : A}

instance : Mul (Heis A c) := ⟨fun x y => ⟨x.a * y.a * c ^ (-2 * x.k * y.m), x.m + y.m, x.k + y.k⟩⟩
instance : One (Heis A c) := ⟨⟨1, 0, 0⟩⟩
instance : Inv (Heis A c) := ⟨fun x => ⟨x.a⁻¹ * c ^ (-2 * x.k * x.m), -x.m, -x.k⟩⟩

theorem hmul (x y : Heis A c) :
    x * y = ⟨x.a * y.a * c ^ (-2 * x.k * y.m), x.m + y.m, x.k + y.k⟩ := rfl
theorem hone : (1 : Heis A c) = ⟨1, 0, 0⟩ := rfl
theorem hinv (x : Heis A c) : x⁻¹ = ⟨x.a⁻¹ * c ^ (-2 * x.k * x.m), -x.m, -x.k⟩ := rfl

theorem zz (e1 e2 e3 e4 : ℤ) (h : e1 + e2 = e3 + e4) : c ^ e1 * c ^ e2 = c ^ e3 * c ^ e4 := by
  rw [← zpow_add, ← zpow_add, h]

instance instGroupHeis : Group (Heis A c) :=
  Group.ofLeftAxioms
    (fun x y z => by
      simp only [hmul, Heis.mk.injEq]
      refine ⟨?_, by ring, by ring⟩
      have := zz (c := c) (-2 * x.k * y.m) (-2 * (x.k + y.k) * z.m) (-2 * y.k * z.m)
        (-2 * x.k * (y.m + z.m)) (by ring)
      calc x.a * y.a * c ^ (-2 * x.k * y.m) * z.a * c ^ (-2 * (x.k + y.k) * z.m)
          = x.a * y.a * z.a * (c ^ (-2 * x.k * y.m) * c ^ (-2 * (x.k + y.k) * z.m)) := by
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = x.a * y.a * z.a * (c ^ (-2 * y.k * z.m) * c ^ (-2 * x.k * (y.m + z.m))) := by
            rw [this]
        _ = x.a * (y.a * z.a * c ^ (-2 * y.k * z.m)) * c ^ (-2 * x.k * (y.m + z.m)) := by
            simp only [mul_comm, mul_left_comm, mul_assoc])
    (fun x => by
      cases x; simp only [hmul, hone, Heis.mk.injEq]
      refine ⟨by simp, by ring, by ring⟩)
    (fun x => by
      simp only [hmul, hinv, hone, Heis.mk.injEq]
      refine ⟨?_, by ring, by ring⟩
      have : c ^ (-2 * x.k * x.m) * c ^ (-2 * -x.k * x.m) = 1 := by
        rw [← zpow_add]; ring_nf; exact zpow_zero c
      calc x.a⁻¹ * c ^ (-2 * x.k * x.m) * x.a * c ^ (-2 * -x.k * x.m)
          = (x.a⁻¹ * x.a) * (c ^ (-2 * x.k * x.m) * c ^ (-2 * -x.k * x.m)) := by
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = 1 := by rw [this, inv_mul_cancel, one_mul])

def iota : A →* Heis A c where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by
    show Heis.mk _ _ _ = Heis.mk _ _ _
    simp

def proj : Heis A c →* Lat.{u} where
  toFun x := ⟨x.m, x.k⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def gAct (g : Lat.{u}) (n : ℤ) : ℤ := n + g.m

def eAct (e : Heis A c) (p : ℤ × A) : ℤ × A := (p.1 + e.m, e.a * c ^ (-2 * e.k * p.1) * p.2)

theorem central : IsCentralExt (iota (A := A) (c := c)) proj := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b h
    have := congrArg Heis.a h
    exact this
  · intro g; exact ⟨⟨1, g.m, g.k⟩, rfl⟩
  · intro e
    constructor
    · intro h
      have hm := congrArg Lat.m h
      have hk := congrArg Lat.k h
      refine ⟨e.a, ?_⟩
      cases e
      simp only [proj, MonoidHom.coe_mk, OneHom.coe_mk] at hm hk
      simp only [iota, MonoidHom.coe_mk, OneHom.coe_mk, Heis.mk.injEq, true_and]
      rw [lone] at hm hk
      exact ⟨hm.symm, hk.symm⟩
    · rintro ⟨a, rfl⟩; rfl
  · intro a e
    simp only [hmul, iota, MonoidHom.coe_mk, OneHom.coe_mk, Heis.mk.injEq]
    refine ⟨?_, by ring, by ring⟩
    simp [mul_comm]

theorem bundle : IsLineBundleAction (iota (A := A) (c := c)) proj gAct eAct := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; show x + 0 = x; ring
  · intro g₁ g₂ x; show x + (g₁.m + g₂.m) = x + g₂.m + g₁.m; ring
  · intro p; show (p.1 + 0, 1 * c ^ (-2 * 0 * p.1) * p.2) = p; simp
  · intro e₁ e₂ p
    show (p.1 + (e₁.m + e₂.m), e₁.a * e₂.a * c ^ (-2 * e₁.k * e₂.m) *
        c ^ (-2 * (e₁.k + e₂.k) * p.1) * p.2) =
      (p.1 + e₂.m + e₁.m, e₁.a * c ^ (-2 * e₁.k * (p.1 + e₂.m)) *
        (e₂.a * c ^ (-2 * e₂.k * p.1) * p.2))
    refine Prod.ext (by simp only; ring) ?_
    simp only
    have := zz (c := c) (-2 * e₁.k * e₂.m) (-2 * (e₁.k + e₂.k) * p.1) (-2 * e₁.k * (p.1 + e₂.m))
      (-2 * e₂.k * p.1) (by ring)
    calc e₁.a * e₂.a * c ^ (-2 * e₁.k * e₂.m) * c ^ (-2 * (e₁.k + e₂.k) * p.1) * p.2
        = e₁.a * e₂.a * p.2 * (c ^ (-2 * e₁.k * e₂.m) * c ^ (-2 * (e₁.k + e₂.k) * p.1)) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ = e₁.a * e₂.a * p.2 * (c ^ (-2 * e₁.k * (p.1 + e₂.m)) * c ^ (-2 * e₂.k * p.1)) := by
          rw [this]
      _ = e₁.a * c ^ (-2 * e₁.k * (p.1 + e₂.m)) * (e₂.a * c ^ (-2 * e₂.k * p.1) * p.2) := by
          simp only [mul_comm, mul_left_comm, mul_assoc]
  · intro e x a; rfl
  · intro e x a₁ a₂
    show e.a * c ^ (-2 * e.k * x) * (a₁ * a₂) = e.a * c ^ (-2 * e.k * x) * a₁ * a₂
    rw [← mul_assoc]
  · intro c' x a; show (x + 0, c' * c ^ (-2 * 0 * x) * a) = (x, c' * a); simp

end

end OMA.P_mo_221519

/-- Lifts of commuting elements differ by central elements, so their commutator is
well defined and a splitting would force it to be trivial; on the line bundle the commutator acts
on the fibre over `g·x₀` by `χ₀ χ₁⁻¹`; a Heisenberg-type extension of `ℤ²` by `A` with cocycle
`c^(-2 k m')` realizes part 3. -/
theorem OMA.solution : type_of% @OMA.S_mo_221519.main := by
  open OMA.S_mo_221519 OMA.P_mo_221519 in
  refine ⟨fun ι π h g t hgt => ⟨fun eg₁ eg₂ et₁ et₂ h1 h2 h3 h4 =>
      indep ι π h g t eg₁ eg₂ et₁ et₂ h1 h2 h3 h4,
      fun eg et h1 h2 hne => nonsplit ι π h g t hgt eg et h1 h2 hne⟩,
    fun ι π gA eA hc hb x₀ g t et χ₀ χ₁ hgt hfix het h0 h1 hne =>
      part2 ι π gA eA hc hb x₀ g t et χ₀ χ₁ hgt hfix het h0 h1 hne, ?_⟩
  intro A _ c hc
  refine ⟨Lat, Heis A c, inferInstance, inferInstance, iota, proj, gAct, eAct, ⟨1, 0⟩, ⟨0, 1⟩,
    central, bundle, ?_, fun n => rfl, fun n => by show n + 0 = n; ring,
    ⟨⟨1, 0, 1⟩, rfl, fun n => by show 1 * c ^ (-2 * 1 * n) * 1 = c ^ (-2 * n); simp⟩, ?_⟩
  · show Lat.mk _ _ = Lat.mk _ _
    simp only [Lat.mk.injEq]; constructor <;> ring
  · have := part2 iota proj gAct eAct central bundle (0 : ℤ) ⟨1, 0⟩ ⟨0, 1⟩ ⟨1, 0, 1⟩
      (1 : A) (c ^ (-2 : ℤ))
      (by show Lat.mk _ _ = Lat.mk _ _; simp only [Lat.mk.injEq]; constructor <;> ring)
      (by show (0 : ℤ) + 0 = 0; ring) rfl
      (by show 1 * c ^ (-2 * 1 * (0 : ℤ)) * 1 = 1; simp)
      (by show 1 * c ^ (-2 * 1 * ((0 : ℤ) + 1)) * 1 = c ^ (-2 : ℤ); simp)
      (by
        intro h
        apply hc
        have h2 : c ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = -(-2) by norm_num, zpow_neg, ← h, inv_one]
        rw [← h2, zpow_two])
    exact this.2
