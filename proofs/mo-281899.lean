import OMAStatements.S_mo_281899
import Mathlib

namespace OMA.P_mo_281899
open OMA.S_mo_281899

theorem leVal_trans : ∀ a b c : Option Int, leVal a b → leVal b c → leVal a c
  | _, _, none, _, _ => trivial
  | none, none, some _, _, h => h
  | some _, none, some _, _, h => absurd h id
  | none, some _, some _, h, _ => absurd h id
  | some a, some b, some c, h1, h2 => by
    simp only [leVal] at h1 h2 ⊢; omega

def W : BuildingAction (Int × Bool) Int where
  one := (0, false)
  mul := affMul
  inv := affInv
  act := affAct
  mul_assoc := by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    cases x <;> cases y <;> cases z <;> simp [affMul] <;> ring
  one_mul := by
    rintro ⟨a, x⟩; simp [affMul]
  mul_left_inv := by
    rintro ⟨a, x⟩; cases x <;> simp [affMul, affInv]
  act_one := by intro x; simp [affAct]
  act_mul := by
    rintro ⟨a, x⟩ ⟨b, y⟩ z
    cases x <;> cases y <;> simp [affMul, affAct] <;> ring

end OMA.P_mo_281899

open OMA.S_mo_281899 OMA.P_mo_281899 in
/-- Every clause unfolds to direct equivariance computations, transitivity of the valuation order, and explicit case analysis in the affine Weyl group of type A1-tilde. -/
theorem OMA.solution : type_of% @OMA.S_mo_281899.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨W, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G1 B1 G2 B2 A1 A2 f fhat hf
    refine ⟨fun x g hg => ?_, fun F g hg => ?_, fun F1 F2 g h12 hg x hx => hg x (h12 x hx)⟩
    · unfold ptStab at *; rw [← hf, hg]
    · rintro y ⟨x, hx, rfl⟩
      rw [← hf, hg x hx]
  · intro G1 B1 G2 B2 G3 B3 A1 A2 A3 f1 f2 fhat1 fhat2 h1 h2 g x
    show fhat2 (fhat1 (A1.act g x)) = _
    rw [h1, h2]
  · intro G1 B1 G2 B2 K1 K2 A1 A2 f fhat k1 k2 kOne1 kOne2 fbar hf hbar hk x g ⟨hs, hk1⟩
    refine ⟨?_, ?_⟩
    · unfold ptStab at *; rw [← hf, hs]
    · rw [hk, hk1, hbar]
  · intro U V r
    refine ⟨?_, fun u v hu hv => V.val_add_ge r u v hu hv, fun u hu => ?_⟩
    · unfold mpSub; rw [V.val_zero]; trivial
    · unfold mpSub at *; rw [V.val_neg]; exact hu
  · intro U V r1 r2 u h hu
    exact leVal_trans _ _ _ (by simp only [leVal]; exact h) hu
  · intro U1 U2 V1 V2 phi r u hphi hu
    exact leVal_trans _ _ _ hu (hphi u)
  · rintro ⟨t, b⟩
    simp only [ptStab, W, affAct, Prod.mk.injEq]
    cases b <;> simp <;> omega
  · rintro ⟨t, b⟩
    simp only [facetStab, W, affAct, Prod.mk.injEq]
    constructor
    · intro h
      have h0 := h 0 (Or.inl rfl)
      have h1 := h 1 (Or.inr rfl)
      cases b <;> simp at h0 h1 ⊢ <;> omega
    · rintro ⟨rfl, rfl⟩ x _
      simp
  · exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · intro g x; rfl
  · intro G1 B1 G2 B2 T A1 A2 f fhat c hf
    refine ⟨fun g x => ?_, fun y h => ?_⟩
    · show (fhat (A1.act g x), c) = (A2.act (f g) (fhat x), c)
      rw [hf]
    · show (A2.act h y, c) = (y, c) ↔ A2.act h y = y
      simp
