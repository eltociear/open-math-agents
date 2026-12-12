import OMAStatements.S_mo_505963
import Mathlib

namespace OMA.P_mo_505963
open OMA.S_mo_505963

theorem act_inj {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) {g g' : G} {x : X}
    (h : T.act g x = T.act g' x) : g = g' :=
  (T.act_free_trans x (T.act g' x)).unique h rfl

theorem act_fix {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) {g : G} {x : X}
    (h : T.act g x = x) : g = 0 :=
  act_inj T (h.trans (T.act_zero x).symm)

theorem torsor_card {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) :
    Nat.card X = Nat.card G := by
  obtain ⟨x0⟩ := T.nonempty
  exact (Nat.card_eq_of_bijective (fun g => T.act g x0)
    ⟨fun g g' h => act_inj T h, fun y => (T.act_free_trans x0 y).exists⟩).symm

theorem card_ker_range {G H : Type} [AddCommGroup G] [AddCommGroup H] (φ : G →+ H) :
    Nat.card G = Nat.card φ.range * Nat.card φ.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv]

variable {H1Z H1_2 H2Z H2_2 H3Z : Type} [AddCommGroup H1Z] [AddCommGroup H1_2]
  [AddCommGroup H2Z] [AddCommGroup H2_2] [AddCommGroup H3Z]

theorem p1a (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) :
    Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have h : w₂ ∈ B.β₂.ker := by rw [B.exact_H2_2]; exact ⟨c, hc⟩
    exact AddMonoidHom.mem_ker.mp h
  · intro h
    have h' : w₂ ∈ B.ρ₂.range := by rw [← B.exact_H2_2]; exact AddMonoidHom.mem_ker.mpr h
    obtain ⟨c, hc⟩ := h'
    exact ⟨⟨c, hc⟩⟩

theorem p1b (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) (c₀ : CharLifts B w₂) :
    Function.Bijective (translateCharLift c₀) := by
  constructor
  · intro x y h
    have h2 : c₀.1 + x.1 = c₀.1 + y.1 := congrArg Subtype.val h
    exact Subtype.ext (add_left_cancel h2)
  · intro c
    have hmem : c.1 - c₀.1 ∈ (mul2 H2Z).range := by
      rw [← B.exact_H2Z_right, AddMonoidHom.mem_ker, map_sub, c.2, c₀.2, sub_self]
    refine ⟨⟨c.1 - c₀.1, hmem⟩, Subtype.ext ?_⟩
    change c₀.1 + (c.1 - c₀.1) = c.1
    abel

variable {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}

theorem p2a (S : SpinCSystem B w₂) (c : CharLifts B w₂) (s : S.SpinC) (hs : S.detClass s = c) :
    ∃ ℓ : S.RigidLift c, S.forget c ℓ = s := by
  obtain ⟨ℓ0⟩ := (S.liftTorsor c).nonempty
  obtain ⟨α, hα⟩ := (S.spinCTorsor.act_free_trans (S.forget c ℓ0) s).exists
  have h1 := S.detClass_equivariant α (S.forget c ℓ0)
  rw [hα, hs, S.forget_detClass] at h1
  have h2 : α ∈ (mul2 H2Z).ker := by
    rw [AddMonoidHom.mem_ker]
    have h3 : mul2 H2Z α + c.1 = 0 + c.1 := by rw [zero_add]; exact h1.symm
    exact add_right_cancel h3
  rw [B.exact_H2Z_left] at h2
  obtain ⟨η, hη⟩ := h2
  exact ⟨(S.liftTorsor c).act η ℓ0, by rw [S.forget_equivariant, hη, hα]⟩

theorem p2c (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ : S.RigidLift c) (η : H1_2) :
    S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
  rw [S.forget_equivariant, AddMonoidHom.mem_ker]
  constructor
  · intro h
    exact act_fix S.spinCTorsor h
  · intro h
    rw [h, S.spinCTorsor.act_zero]

theorem p2b (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ₁ ℓ₂ : S.RigidLift c) :
    S.forget c ℓ₁ = S.forget c ℓ₂ ↔ ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂ := by
  constructor
  · intro h
    obtain ⟨η, hη⟩ := ((S.liftTorsor c).act_free_trans ℓ₁ ℓ₂).exists
    have h2 : η ∈ B.β₁.ker := (p2c S c ℓ₁ η).mp (by rw [hη, h])
    rw [B.exact_H1_2] at h2
    obtain ⟨α, hα⟩ := h2
    exact ⟨α, by rw [hα, hη]⟩
  · rintro ⟨α, rfl⟩
    symm
    apply (p2c S c ℓ₁ _).mpr
    rw [B.exact_H1_2]
    exact ⟨α, rfl⟩

theorem p3a (S : SpinCSystem B w₂) : Function.Bijective (totalForgetQuot S) := by
  constructor
  · rintro ⟨c1, q1⟩ ⟨c2, q2⟩
    refine Quotient.inductionOn q1 (fun ℓ1 => ?_)
    refine Quotient.inductionOn q2 (fun ℓ2 => ?_)
    intro h
    change S.forget c1 ℓ1 = S.forget c2 ℓ2 at h
    have hc : c1 = c2 := by rw [← S.forget_detClass c1 ℓ1, h, S.forget_detClass]
    subst hc
    exact congrArg (Sigma.mk c1)
      (Quotient.sound (s := gaugeOrbitSetoid S c1) ((p2b S c1 ℓ1 ℓ2).mp h))
  · intro s
    obtain ⟨ℓ, hℓ⟩ := p2a S (S.detClass s) s rfl
    exact ⟨⟨S.detClass s, Quotient.mk _ ℓ⟩, hℓ⟩

theorem p3b (S : SpinCSystem B w₂) (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
    (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s) : Function.Bijective (fiberParam S s ℓ₀ hℓ₀) := by
  constructor
  · intro η η' h
    have h1 : (⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η.1 ℓ₀⟩ :
        Σ c : CharLifts B w₂, S.RigidLift c) =
        ⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η'.1 ℓ₀⟩ := congrArg Subtype.val h
    have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    exact Subtype.ext (act_inj _ h2)
  · rintro ⟨⟨c, ℓ⟩, hp⟩
    change S.forget c ℓ = s at hp
    have hc : c = S.detClass s := by rw [← hp, S.forget_detClass]
    subst hc
    obtain ⟨η, hη⟩ := ((S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ).exists
    have hk : η ∈ B.β₁.ker := (p2c S _ ℓ₀ η).mp (by rw [hη, hp, hℓ₀])
    refine ⟨⟨η, hk⟩, Subtype.ext ?_⟩
    change (⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η ℓ₀⟩ :
        Σ c : CharLifts B w₂, S.RigidLift c) = ⟨S.detClass s, ℓ⟩
    rw [hη]

theorem p4 [Fintype H1_2] [Fintype H2Z] (S : SpinCSystem B w₂) :
    Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker ∧
    Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z ∧
    Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
    Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC ∧
    Nat.card S.SpinC = Nat.card H2Z := by
  have hA := card_ker_range B.β₁
  have hB := card_ker_range (mul2 H2Z)
  have hC : Nat.card B.β₁.range = Nat.card (mul2 H2Z).ker := by rw [B.exact_H2Z_left]
  have hS : Nat.card S.SpinC = Nat.card H2Z := torsor_card S.spinCTorsor
  have h1 : Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker := by
    rw [hA, hB, hC]; ring
  have h2 : Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z := by
    rw [← B.exact_H1_2, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv,
      hC, hB]
    ring
  refine ⟨h1, h2, ?_, Nat.card_eq_of_bijective _ (p3a S), hS⟩
  obtain ⟨s0⟩ := S.spinCTorsor.nonempty
  have hCL : Nat.card (CharLifts B w₂) = Nat.card (mul2 H2Z).range :=
    (Nat.card_eq_of_bijective _ (p1b B w₂ (S.detClass s0))).symm
  have hf : Function.Bijective (fun p : CharLifts B w₂ × H1_2 =>
      (⟨p.1, (S.liftTorsor p.1).act p.2 (Classical.choice (S.liftTorsor p.1).nonempty)⟩ :
        Σ c : CharLifts B w₂, S.RigidLift c)) := by
    constructor
    · rintro ⟨c, η⟩ ⟨c', η'⟩ h
      dsimp only at h
      have hc : c = c' := congrArg Sigma.fst h
      subst hc
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      rw [act_inj _ h2]
    · rintro ⟨c, ℓ⟩
      obtain ⟨η, hη⟩ := ((S.liftTorsor c).act_free_trans
        (Classical.choice (S.liftTorsor c).nonempty) ℓ).exists
      exact ⟨(c, η), by simp only [hη]⟩
  have hcard := Nat.card_eq_of_bijective _ hf
  rw [← hcard, Nat.card_prod, hCL, hS, mul_comm, h1]

abbrev G := ZMod 4 × ZMod 2

def bet : G →+ G := AddMonoidHom.prodMap (mul2 (ZMod 4)) (AddMonoidHom.id (ZMod 2))

def BB : BocksteinData G G G G G where
  ρ₁ := mul2 G
  β₁ := bet
  ρ₂ := bet
  β₂ := mul2 G
  exact_H1_2 := by ext x; revert x; decide
  exact_H2Z_left := by ext x; revert x; decide
  exact_H2Z_right := by ext x; revert x; decide
  exact_H2_2 := by ext x; revert x; decide

def regT (A : Type) [AddCommGroup A] : AddGroupTorsor A A where
  act g x := g + x
  nonempty := ⟨0⟩
  act_zero := zero_add
  act_add := add_assoc
  act_free_trans x y := ⟨y - x, sub_add_cancel y x, fun _ h => eq_sub_of_add_eq h⟩

def half (c : G) : G := if c = 0 then 0 else ((1 : ZMod 4), (0 : ZMod 2))

theorem bet_mul2 : ∀ s : G, bet (mul2 G s) = 0 := by decide

theorem half_ok : ∀ (x ℓ : G), bet x = 0 → mul2 G (bet ℓ + half x) = x := by decide

def SS : SpinCSystem BB (0 : G) where
  SpinC := G
  spinCTorsor := regT G
  detClass s := ⟨mul2 G s, bet_mul2 s⟩
  detClass_equivariant α s := map_add (mul2 G) α s
  RigidLift _ := G
  liftTorsor _ := regT G
  forget c ℓ := bet ℓ + half c.1
  forget_detClass c ℓ := Subtype.ext (half_ok c.1 ℓ c.2)
  forget_equivariant c η ℓ := by
    change bet (η + ℓ) + half c.1 = bet η + (bet ℓ + half c.1)
    rw [map_add, add_assoc]

theorem k1 : Nat.card (mul2 G).range = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem k2 : Nat.card bet.ker = 2 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem k3 : Nat.card bet.range = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem k4 : Nat.card G = 8 := by
  rw [Nat.card_eq_fintype_card]; decide

end OMA.P_mo_505963

open OMA.S_mo_505963 OMA.P_mo_505963 in
/-- Diagram chase in the Bockstein exact sequence using free transitivity of the torsor actions; cardinalities via first isomorphism theorem and Lagrange; the witness is the 2-periodic sequence on Z/4 x Z/2. -/
theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂
    exact ⟨p1a B w₂, p1b B w₂⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S c
    exact ⟨p2a S c, p2b S c, p2c S c⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S
    exact ⟨p3a S, p3b S⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ _ _ B w₂ S
    exact p4 S
  · refine ⟨G, G, G, G, G, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, BB, 0, SS, ?_⟩
    obtain ⟨-, -, h3, h4, -⟩ := p4 SS
    have hs : Nat.card SS.SpinC = 8 := k4
    have hk : Nat.card BB.β₁.ker = 2 := k2
    exact ⟨hs, k1, hk, k3, by rw [h3, hs, hk], by rw [h4, hs]⟩
