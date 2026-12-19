import OMAStatements.S_mo_513730
import Mathlib

namespace OMA.P_mo_513730
open OMA.S_mo_513730

section
variable {G : Type} (M : CMGroup G)

lemma cl (g y : G) : M.mul (M.inv g) (M.mul g y) = y := by
  rw [← M.mul_assoc, M.inv_mul_cancel, M.one_mul]
lemma cl' (g y : G) : M.mul g (M.mul (M.inv g) y) = y := by
  rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul]
lemma cr (y g : G) : M.mul (M.mul y g) (M.inv g) = y := by
  rw [M.mul_assoc, M.mul_inv_cancel, M.mul_one]
lemma cr' (y g : G) : M.mul (M.mul y (M.inv g)) g = y := by
  rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one]
lemma inv_unique (a b : G) (h : M.mul a b = M.one) : M.inv a = b := by
  have := cl M a b
  rw [h, M.mul_one] at this; exact this
lemma inv_inv (a : G) : M.inv (M.inv a) = a := inv_unique M _ _ (M.inv_mul_cancel a)
lemma mul_inv_rev (a b : G) : M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) :=
  inv_unique M _ _ (by rw [M.mul_assoc, cl' M b (M.inv a), M.mul_inv_cancel])
lemma inv_conj : M.inv M.conj = M.conj := inv_unique M _ _ M.conj_sq

lemma refl_refl (Φ : G → Prop) (g : G) :
    reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
  constructor
  · intro h y
    have := h (M.inv (M.mul y g))
    simp only [reflexType, mul_inv_rev M, inv_inv M, cr M] at this
    exact this.symm
  · intro h x
    show Φ (M.inv x) ↔ Φ (M.inv (M.mul g x))
    rw [mul_inv_rev M]
    have := h (M.mul (M.inv x) (M.inv g))
    rw [cr' M] at this
    exact this.symm

lemma part1 (H Φ : G → Prop) (h : IsCMType G M H Φ) :
    IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
      (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
      (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g) := by
  obtain ⟨_, _, _, hpart⟩ := h
  refine ⟨⟨⟨fun x => by rw [M.one_mul], fun a b ha hb x => ?_, fun a ha x => ?_⟩, ?_, ?_, ?_⟩,
    ?_, refl_refl M Φ, ?_, ?_⟩
  · rw [M.mul_assoc]; exact (hb x).trans (ha _)
  · have := ha (M.mul (M.inv a) x)
    rw [cl' M] at this; exact this.symm
  · intro hc
    have h1 := hc M.one
    have h2 := hpart M.one
    rw [M.mul_one] at h1 h2
    tauto
  · intro g k hg hk
    show Φ (M.inv (M.mul g k))
    rw [mul_inv_rev M]
    have := hk (M.mul (M.inv k) (M.inv g))
    rw [cl' M] at this
    exact this.mpr hg
  · intro g
    show (Φ (M.inv g) ∨ Φ (M.inv (M.mul M.conj g))) ∧
      ¬ (Φ (M.inv g) ∧ Φ (M.inv (M.mul M.conj g)))
    rw [mul_inv_rev M, inv_conj M, ← M.conj_comm]
    exact hpart (M.inv g)
  · intro g
    constructor
    · intro h y
      have := h (M.inv (M.mul g y))
      simp only [reflexType, mul_inv_rev M, inv_inv M, cl M] at this
      exact this.symm
    · intro h x
      show Φ (M.inv x) ↔ Φ (M.inv (M.mul x g))
      rw [mul_inv_rev M]
      have := h (M.mul (M.inv g) (M.inv x))
      rw [cl' M] at this
      exact this.symm
  · intro g
    show Φ (M.inv (M.inv g)) ↔ Φ g
    rw [inv_inv M]
  · constructor
    · intro hp g; exact (refl_refl M Φ g).trans (hp g)
    · intro hp g; exact (refl_refl M Φ g).symm.trans (hp g)

end

lemma tab4 (Φ : Fin 4 → Prop) :
    ∃ b0 b1 b2 b3 : Bool, Φ = fun g => ![b0, b1, b2, b3] g = true := by
  classical
  refine ⟨decide (Φ 0), decide (Φ 1), decide (Φ 2), decide (Φ 3), funext fun g => propext ?_⟩
  fin_cases g <;> simp

lemma tabV (Φ : Bool × Bool → Prop) :
    ∃ b0 b1 b2 b3 : Bool, Φ = fun g => cond g.1 (cond g.2 b3 b2) (cond g.2 b1 b0) = true := by
  classical
  refine ⟨decide (Φ (false, false)), decide (Φ (false, true)), decide (Φ (true, false)),
    decide (Φ (true, true)), funext fun g => propext ?_⟩
  rcases g with ⟨_ | _, _ | _⟩ <;> simp

lemma tabD (Φ : D4 → Prop) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      Φ = fun g => D4.rec (motive := fun _ => Bool) b0 b1 b2 b3 b4 b5 b6 b7 g = true := by
  classical
  refine ⟨decide (Φ .e), decide (Φ .r), decide (Φ .r2), decide (Φ .r3), decide (Φ .s),
    decide (Φ .rs), decide (Φ .r2s), decide (Φ .r3s), funext fun g => propext ?_⟩
  cases g <;> simp

instance instFintypeD4 : Fintype D4 :=
  Fintype.ofList [.e, .r, .r2, .r3, .s, .rs, .r2s, .r3s] (fun x => by cases x <;> simp)

end OMA.P_mo_513730

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
open OMA.P_mo_513730 OMA.S_mo_513730 in
/-- General reflex identities from the group axioms (inverse of products, central involutive conj);
the C4, V4, D4 cases by encoding Φ as a Boolean table and kernel decision. -/
theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  refine ⟨fun G M H Φ h => part1 M H Φ h, ?_, ?_, ?_, ?_⟩
  · intro G M H Φ hcomm _ hprim g
    rw [← hprim g]
    exact forall_congr' fun x => by rw [hcomm g x]
  · intro Φ
    obtain ⟨b0, b1, b2, b3, rfl⟩ := tab4 Φ
    revert b0 b1 b2 b3
    unfold IsCMType IsSubgroup IsPrimitive rightStab reflexSubgroup
    decide +kernel
  · intro Φ
    obtain ⟨b0, b1, b2, b3, rfl⟩ := tabV Φ
    revert b0 b1 b2 b3
    unfold IsCMType IsSubgroup IsPrimitive rightStab reflexSubgroup
    beta_reduce
    decide +kernel
  · intro Φ
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := tabD Φ
    revert b0 b1 b2 b3 b4 b5 b6 b7
    unfold IsCMType IsSubgroup IsPrimitive rightStab reflexSubgroup reflexType
    beta_reduce
    decide +kernel
