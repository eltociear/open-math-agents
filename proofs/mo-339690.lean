import OMAStatements.S_mo_339690
import Mathlib

namespace OMA.P_mo_339690
open OMA.S_mo_339690

theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem hom_val {m : ℕ} [NeZero m] {A : Type} [AddCommGroup A] (f : ZMod m →+ A) (g : ZMod m) :
    f g = g.val • f 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val g, ← nsmul_one]
  rw [map_nsmul]

theorem embed_nat (n : ℕ) : (n : ZMod 4) + (n : ZMod 4) = embed2 (n : ZMod 2) := by
  rw [← ZMod.natCast_mod n 4, ← ZMod.natCast_mod n 2]
  have h : n % 2 = (n % 4) % 2 := by omega
  rw [h]
  generalize hr : n % 4 = r
  have : r < 4 := by omega
  interval_cases r <;> decide

theorem part1a (G : Type) [AddCommGroup G] (ψ : G →+ ZMod 2) (χ : G →+ ZMod 4)
    (h : IsDual4Lift ψ χ) : VanishesOnTwoTorsion ψ := by
  intro g hg
  have := h g
  rw [← map_add, hg, map_zero] at this
  rcases two_cases (ψ g) with h0 | h0
  · exact h0
  · rw [h0] at this; exact absurd this (by decide)

theorem part1b (m : ℕ) (hm : 1 ≤ m) (ψ : ZMod m →+ ZMod 2) :
    (∃ χ : ZMod m →+ ZMod 4, IsDual4Lift ψ χ) ↔ VanishesOnTwoTorsion ψ := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨χ, h⟩; exact part1a _ ψ χ h
  · intro hv
    rcases two_cases (ψ 1) with h1 | h1
    · refine ⟨0, fun g => ?_⟩
      rw [hom_val ψ g, h1, smul_zero]; rfl
    · have hψ : ∀ n : ℕ, ψ (n : ZMod m) = (n : ZMod 2) := by
        intro n; rw [← nsmul_one, map_nsmul, h1, nsmul_one]
      have h2 : 2 ∣ m := by
        have := hψ m
        rw [ZMod.natCast_self, map_zero] at this
        exact (ZMod.natCast_eq_zero_iff m 2).mp this.symm
      obtain ⟨k, rfl⟩ := h2
      have h4 : 4 ∣ 2 * k := by
        have := hv (k : ZMod (2 * k)) (by
          rw [← Nat.cast_add, show k + k = 2 * k by ring, ZMod.natCast_self])
        rw [hψ k] at this
        have := (ZMod.natCast_eq_zero_iff k 2).mp this
        omega
      refine ⟨(ZMod.castHom h4 (ZMod 4)).toAddMonoidHom, fun g => ?_⟩
      rw [← ZMod.natCast_zmod_val g, hψ]
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_natCast]
      exact embed_nat _

theorem part1c (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂] (ψ : G₁ × G₂ →+ ZMod 2) :
    (∃ χ : G₁ × G₂ →+ ZMod 4, IsDual4Lift ψ χ) ↔
      (∃ χ₁ : G₁ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inl G₁ G₂)) χ₁) ∧
      (∃ χ₂ : G₂ →+ ZMod 4, IsDual4Lift (ψ.comp (AddMonoidHom.inr G₁ G₂)) χ₂) := by
  constructor
  · rintro ⟨χ, h⟩
    exact ⟨⟨χ.comp (AddMonoidHom.inl G₁ G₂), fun g => h _⟩,
      ⟨χ.comp (AddMonoidHom.inr G₁ G₂), fun g => h _⟩⟩
  · rintro ⟨⟨χ₁, h1⟩, ⟨χ₂, h2⟩⟩
    refine ⟨χ₁.comp (AddMonoidHom.fst G₁ G₂) + χ₂.comp (AddMonoidHom.snd G₁ G₂), ?_⟩
    rintro ⟨g1, g2⟩
    show χ₁ g1 + χ₂ g2 + (χ₁ g1 + χ₂ g2) = embed2 (ψ (g1, g2))
    have h1' : χ₁ g1 + χ₁ g1 = embed2 (ψ (AddMonoidHom.inl G₁ G₂ g1)) := h1 g1
    have h2' : χ₂ g2 + χ₂ g2 = embed2 (ψ (AddMonoidHom.inr G₁ G₂ g2)) := h2 g2
    rw [show ((g1, g2) : G₁ × G₂) = AddMonoidHom.inl G₁ G₂ g1 + AddMonoidHom.inr G₁ G₂ g2 by simp,
      map_add, map_add, ← h1', ← h2']
    abel

theorem part1d (m : ℕ) (hm : 1 ≤ m) :
    (∃ χ : ZMod m →+ ZMod 4, Function.Surjective χ) ↔ 4 ∣ m := by
  have : NeZero m := ⟨by omega⟩
  constructor
  · rintro ⟨χ, hχ⟩
    obtain ⟨g, hg⟩ := hχ 1
    rw [hom_val χ g, nsmul_eq_mul] at hg
    have hm0 : (m : ZMod 4) * χ 1 = 0 := by
      rw [← nsmul_eq_mul, ← map_nsmul, nsmul_one, ZMod.natCast_self, map_zero]
    have : (m : ZMod 4) = 0 := by
      calc (m : ZMod 4) = (m : ZMod 4) * ((g.val : ZMod 4) * χ 1) := by rw [hg, mul_one]
        _ = (g.val : ZMod 4) * ((m : ZMod 4) * χ 1) := by ring
        _ = 0 := by rw [hm0, mul_zero]
    exact (ZMod.natCast_eq_zero_iff m 4).mp this
  · intro h
    exact ⟨(ZMod.castHom h (ZMod 4)).toAddMonoidHom, ZMod.ringHom_surjective _⟩

theorem part2 (t : ℕ) (R : Matrix (Fin t) (Fin t) (ZMod 2)) (hR : IsRedeiMatrix R) :
    (∀ i : Fin t, ∑ j : Fin t, R i j = 0) ∧
      Matrix.mulVec R (fun _ => (1 : ZMod 2)) = 0 ∧
      (∀ v : Fin t → ZMod 2, IsRedeiSplitting R v ↔ Matrix.mulVec R v = 0) := by
  have hrow : ∀ i, ∑ j : Fin t, R i j = 0 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← hR i]
    exact (by decide : ∀ x : ZMod 2, x + x = 0) _
  refine ⟨hrow, ?_, ?_⟩
  · funext i; simp [Matrix.mulVec, dotProduct, hrow i]
  · intro v
    have key : ∀ i, R.mulVec v i = ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rcases two_cases (v j) with h | h <;> simp [h]
    have key2 : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => v j = 1), R i j =
        ∑ j ∈ Finset.univ.filter (fun j => v j = 0), R i j := by
      intro i
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j = 1) (R i)
      rw [hrow i] at hs
      have hf : Finset.univ.filter (fun j => ¬ v j = 1) = Finset.univ.filter (fun j => v j = 0) := by
        apply Finset.filter_congr
        intro j _
        rcases two_cases (v j) with h | h <;> simp [h]
      rw [hf] at hs
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hs
    constructor
    · rintro ⟨h0, h1⟩
      funext i
      rw [key]
      rcases two_cases (v i) with h | h
      · exact h0 i h
      · rw [key2]; exact h1 i h
    · intro h
      refine ⟨fun i _ => ?_, fun i _ => ?_⟩
      · rw [← key, h]; rfl
      · rw [← key2, ← key, h]; rfl

end OMA.P_mo_339690

open OMA.S_mo_339690 OMA.P_mo_339690 in
/-- Cyclic/product lifting via explicit cast homs, Rédei rows sum to zero, bounded enumeration of reduced forms, Fermat for Euler criterion, finite decides. -/
theorem OMA.solution : type_of% @OMA.S_mo_339690.main := by
  refine ⟨⟨part1a, part1b, part1c, part1d⟩, part2, ⟨?_, by decide, by decide, ?_, by decide, ?_,
    by decide, by decide, ?_, by decide, by decide⟩, ?_, ⟨by decide, by decide⟩, ⟨by decide, 18, by decide⟩⟩
  case refine_5 =>
    intro p _ hp4 a ha ⟨x, hx⟩
    subst hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at ha
    rw [← pow_mul, show 4 * ((p - 1) / 4) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  all_goals (
    intro a b c
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      have ha : a ≤ 4 := by
        nlinarith [mul_le_mul_of_nonneg_left h3 h2.le,
          mul_nonneg (sub_nonneg.2 h5) (by linarith : (0:ℤ) ≤ a + b)]
      interval_cases a <;> interval_cases b <;> norm_num at h1 h3 h6 ⊢ <;> omega
    · intro h
      simp only [Prod.mk.injEq] at h
      first
      | (rcases h with h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> unfold IsReducedForm <;> norm_num)
      | (rcases h with h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> unfold IsReducedForm <;> norm_num))
