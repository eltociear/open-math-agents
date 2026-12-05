import OMAReductions.R_oeis_a399358_R1
import Mathlib

/-! `oeis-a399358.R1.H4`: for a prime `p ≡ 43 (mod 84)` the curve `y² = x³ + 7` has at most
`2p + 1` points over `F_p`, and the number of points is `≡ 1 (mod 3)`.

The range/`%` filter is transferred to `ZMod p × ZMod p`.  Each `x` carries at most two `y`.
Since `p ≡ 3 (mod 4)` and `p ≡ 1 (mod 7)`, quadratic reciprocity makes `7` a non-residue, so no
solution has `x = 0`; multiplication of `x` by a primitive cube root of unity is then a
fixed-point-free permutation of order three of the affine solutions. -/

namespace OMA.A399358H4
open Finset

/-- Affine solutions over `ZMod p`. -/
abbrev sols (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun xy => xy.2 ^ 2 = xy.1 ^ 3 + 7

theorem pointCount_eq (p : ℕ) [Fact p.Prime] :
    OMA.S_oeis_a399358.pointCount p = (sols p).card + 1 := by
  unfold OMA.S_oeis_a399358.pointCount
  congr 1
  apply Finset.card_bij' (fun xy _ => ((xy.1 : ZMod p), (xy.2 : ZMod p)))
    (fun xy _ => (xy.1.val, xy.2.val))
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and]
    have := (ZMod.natCast_eq_natCast_iff' (a.2 ^ 2) (a.1 ^ 3 + 7) p).mpr ha.2
    push_cast at this
    exact this
  · intro a ha
    simp only [sols, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    push_cast
    simpa using ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha
    ext
    · simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1.1]
    · simp [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1.2]
  · intro a _
    ext <;> simp

theorem card_sqrt_le (p : ℕ) [Fact p.Prime] (c : ZMod p) :
    (univ.filter fun y : ZMod p => y ^ 2 = c).card ≤ 2 := by
  by_cases h : ∃ y0 : ZMod p, y0 ^ 2 = c
  · obtain ⟨y0, rfl⟩ := h
    have hsub : (univ.filter fun y : ZMod p => y ^ 2 = y0 ^ 2) ⊆ {y0, -y0} := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      simp only [mem_insert, mem_singleton]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hy
    exact (card_le_card hsub).trans card_le_two
  · have hemp : (univ.filter fun y : ZMod p => y ^ 2 = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y _ hy
      exact h ⟨y, hy⟩
    simp [hemp]

theorem card_sols (p : ℕ) [Fact p.Prime] :
    (sols p).card = ∑ x : ZMod p, (univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + 7).card := by
  simp only [sols, card_filter]
  rw [Fintype.sum_prod_type]

theorem card_sols_le (p : ℕ) [Fact p.Prime] : (sols p).card ≤ 2 * p := by
  rw [card_sols]
  refine (Finset.sum_le_sum fun x _ => card_sqrt_le p (x ^ 3 + 7)).trans_eq ?_
  simp [ZMod.card, mul_comm]

theorem seven_nonsq (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) : ¬ IsSquare (7 : ZMod p) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have key := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p := p) (q := 7)
    (by omega) (by norm_num) (by omega)
  have h1 : ((p : ℕ) : ZMod 7) = 1 := by
    have : ((p : ℕ) : ZMod 7) = ((1 : ℕ) : ZMod 7) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by omega)
    simpa using this
  rw [h1] at key
  intro hs
  exact key.mp (by simpa using hs) ⟨1, by simp⟩

theorem exists_omega (p : ℕ) [Fact p.Prime] (h : p % 3 = 1) :
    ∃ w : ZMod p, w ^ 3 = 1 ∧ w ≠ 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  refine ⟨((g ^ ((p - 1) / 3) : (ZMod p)ˣ) : ZMod p), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega, ← ho,
      pow_orderOf_eq_one]
    rfl
  · intro hw
    have h1 : g ^ ((p - 1) / 3) = 1 := Units.ext (by simpa using hw)
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [ho] at h2
    have h3 := Nat.le_of_dvd (by omega) h2
    omega

theorem three_dvd_card_sols (p : ℕ) [Fact p.Prime] (h : p % 84 = 43) : 3 ∣ (sols p).card := by
  obtain ⟨w, hw3, hw1⟩ := exists_omega p (by omega)
  have hns := seven_nonsq p h
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw3
  have hw6 : w ^ 2 * w = 1 := by rw [← hw3]; ring
  have hw6' : w * w ^ 2 = 1 := by rw [← hw3]; ring
  let σ : Equiv.Perm {xy : ZMod p × ZMod p // xy ∈ sols p} :=
    { toFun := fun a => ⟨(w * a.1.1, a.1.2), by
        have ha := a.2
        simp only [sols, mem_filter, mem_univ, true_and] at ha ⊢
        rw [ha, mul_pow, hw3, one_mul]⟩
      invFun := fun a => ⟨(w ^ 2 * a.1.1, a.1.2), by
        have ha := a.2
        simp only [sols, mem_filter, mem_univ, true_and] at ha ⊢
        rw [ha, mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, hw3, one_pow,
          one_mul]⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Prod.ext
        · show w ^ 2 * (w * a.1.1) = a.1.1
          rw [← mul_assoc, hw6, one_mul]
        · rfl
      right_inv := by
        intro a
        apply Subtype.ext
        apply Prod.ext
        · show w * (w ^ 2 * a.1.1) = a.1.1
          rw [← mul_assoc, hw6', one_mul]
        · rfl }
  have hσ : σ ^ 3 ^ 1 = 1 := by
    ext a
    · show w * (w * (w * a.1.1)) = a.1.1
      rw [← mul_assoc, ← mul_assoc, ← pow_two, hw6, one_mul]
    · rfl
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  by_contra hnd
  have hnd' : ¬ 3 ∣ Fintype.card {xy : ZMod p × ZMod p // xy ∈ sols p} := by
    rwa [Fintype.card_coe]
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime hnd' hσ
  have hx : w * a.1.1 = a.1.1 := congrArg (fun b => b.1.1) ha
  have hx0 : a.1.1 = 0 := by
    have : (w - 1) * a.1.1 = 0 := by rw [sub_mul, hx, one_mul, sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hw1
    · exact h0
  have hmem := a.2
  simp only [sols, mem_filter, mem_univ, true_and] at hmem
  rw [hx0] at hmem
  apply hns
  refine ⟨a.1.2, ?_⟩
  rw [← pow_two, hmem]
  ring

end OMA.A399358H4

theorem OMA.solution : OMA.R_oeis_a399358_R1.H4 := by
  intro p hp h
  have : Fact p.Prime := ⟨hp⟩
  rw [OMA.A399358H4.pointCount_eq]
  have h1 := OMA.A399358H4.card_sols_le p
  have h2 := OMA.A399358H4.three_dvd_card_sols p h
  constructor <;> omega
