import OMAReductions.R_oeis_a399358_R1
import Mathlib

/-! `oeis-a399358.R1.H3`: for a prime `p ≡ 1 (mod 6)`, the number of points of `y² = x³ + 7`
over `F_p` satisfies `N + C((p-1)/2, (p-1)/3) · 7^((p-1)/6) ≡ 1 (mod p)`.

The range/`%` filter is transferred to `ZMod p × ZMod p`.  By Euler's criterion the number of
square roots of `c` is `1 + c^((p-1)/2)` in `F_p` (also for `c = 0`), so the affine count is
`Σ_x (x³ + 7)^((p-1)/2)`.  Expanding binomially and using that `Σ_x x^j` is `-1` when
`j > 0` and `(p-1) ∣ j` and `0` otherwise, only the term `3k = p - 1` survives. -/

namespace OMA.A399358H3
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

theorem card_sols (p : ℕ) [Fact p.Prime] :
    (sols p).card = ∑ x : ZMod p, (univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + 7).card := by
  simp only [sols, card_filter]
  rw [Fintype.sum_prod_type]

theorem card_sqrt_cast (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    (((univ.filter fun y : ZMod p => y ^ 2 = c).card : ℕ) : ZMod p) = 1 + c ^ (p / 2) := by
  have hp := (Fact.out : p.Prime).two_le
  have hpos : p / 2 ≠ 0 := by omega
  by_cases hc : c = 0
  · subst hc
    have hset : (univ.filter fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hset, zero_pow hpos]
    simp
  · by_cases hs : IsSquare c
    · obtain ⟨y0, rfl⟩ := hs
      have hy0 : y0 ≠ 0 := by
        rintro rfl
        simp at hc
      have hne : y0 ≠ -y0 := by
        intro h
        have h2 : (2 : ZMod p) * y0 = 0 := by linear_combination h
        rcases mul_eq_zero.mp h2 with h3 | h3
        · have h4 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
          have h5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).mp h4)
          omega
        · exact hy0 h3
      have hset : (univ.filter fun y : ZMod p => y ^ 2 = y0 * y0) = {y0, -y0} := by
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        rw [← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hset, card_pair hne, (ZMod.euler_criterion p hc).mp ⟨y0, rfl⟩]
      norm_num
    · have hemp : (univ.filter fun y : ZMod p => y ^ 2 = c) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro y _ hy
        exact hs ⟨y, by rw [← hy, pow_two]⟩
      have hneg := (ZMod.pow_div_two_eq_neg_one_or_one p hc).resolve_left
        (fun h => hs ((ZMod.euler_criterion p hc).mpr h))
      rw [hemp, hneg]
      simp

theorem sum_pow (p : ℕ) [Fact p.Prime] (j : ℕ) (hj : j ≠ 0) :
    ∑ x : ZMod p, x ^ j = if p - 1 ∣ j then -1 else 0 := by
  have hu := FiniteField.sum_pow_units (ZMod p) j
  rw [ZMod.card] at hu
  rw [← hu]
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hmap : univ.map φ = univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, true_and, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.ne_zero
    · intro h
      exact ⟨Units.mk0 x h, rfl⟩
  calc ∑ x : ZMod p, x ^ j = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ j := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hj, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ j : ZMod p) := by
        rw [← hmap, sum_map]
        rfl

theorem card_sols_cast (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (hp : p = 6 * n + 1) :
    (((sols p).card : ℕ) : ZMod p) = -(((3 * n).choose (2 * n) : ℕ) : ZMod p) * 7 ^ n := by
  have hp2 : p ≠ 2 := by omega
  have hm : p / 2 = 3 * n := by omega
  have e1 : ∑ x : ZMod p, (((univ.filter fun y : ZMod p => y ^ 2 = x ^ 3 + 7).card : ℕ) : ZMod p)
      = ∑ x : ZMod p, (1 + (x ^ 3 + 7) ^ (3 * n)) :=
    Finset.sum_congr rfl (fun x _ => by rw [card_sqrt_cast p hp2, hm])
  have e2 : ∑ _x : ZMod p, (1 : ZMod p) = 0 := by simp [ZMod.card]
  have e3 : ∑ x : ZMod p, (x ^ 3 + 7) ^ (3 * n)
      = ∑ k ∈ range (3 * n + 1),
          (∑ x : ZMod p, x ^ (3 * k)) * (7 ^ (3 * n - k) * ((3 * n).choose k : ZMod p)) := by
    calc ∑ x : ZMod p, (x ^ 3 + 7) ^ (3 * n)
        = ∑ x : ZMod p, ∑ k ∈ range (3 * n + 1),
            x ^ (3 * k) * (7 ^ (3 * n - k) * ((3 * n).choose k : ZMod p)) :=
          Finset.sum_congr rfl fun x _ => by
            rw [add_pow]
            exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_assoc]
      _ = ∑ k ∈ range (3 * n + 1), ∑ x : ZMod p,
            x ^ (3 * k) * (7 ^ (3 * n - k) * ((3 * n).choose k : ZMod p)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  rw [card_sols, Nat.cast_sum, e1, Finset.sum_add_distrib, e2, e3, Finset.sum_eq_single (2 * n)]
  · rw [sum_pow p (3 * (2 * n)) (by omega), if_pos (by rw [hp]; exact ⟨1, by omega⟩),
      show 3 * n - 2 * n = n by omega]
    ring
  · intro k hk hne
    rw [mem_range] at hk
    by_cases hk0 : k = 0
    · subst hk0
      simp [ZMod.card]
    · rw [sum_pow p (3 * k) (by omega), if_neg, zero_mul]
      rintro ⟨d, hd⟩
      have hd' : 3 * k = 6 * n * d := by rw [hd, hp, Nat.add_sub_cancel]
      rcases d with _ | _ | d
      · omega
      · omega
      · have h12 : 6 * n * (d + 1 + 1) = 6 * n * d + 12 * n := by ring
        omega
  · intro h
    exact absurd (mem_range.mpr (by omega)) h

end OMA.A399358H3

theorem OMA.solution : OMA.R_oeis_a399358_R1.H3 := by
  intro p hp h6 h3
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ : ∃ n, p = 6 * n + 1 := ⟨p / 6, by omega⟩
  have hn0 : 0 < n := by omega
  rw [show (p - 1) / 2 = 3 * n by omega, show (p - 1) / 3 = 2 * n by omega,
    show (p - 1) / 6 = n by omega, OMA.A399358H3.pointCount_eq,
    ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [OMA.A399358H3.card_sols_cast p n hn0 hn]
  ring
