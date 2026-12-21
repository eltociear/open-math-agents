import OMAStatements.S_mo_185229
import Mathlib

namespace OMA.Sol185229
open OMA.S_mo_185229

theorem two_dvd (c : ℤ) : (2 : ℤ) ∣ c * (c + 1) := even_iff_two_dvd.mp (Int.even_mul_succ_self c)

theorem two_dvd' (c : ℤ) : (2 : ℤ) ∣ c * (c - 1) := by
  have := two_dvd (c - 1)
  rw [sub_add_cancel] at this
  rwa [mul_comm] at this

theorem dvd_zmod (x : ℤ) (d : ℕ) [NeZero d] (h : (x : ZMod d) = 0) : (d : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x d).mp h

theorem d6 (n : ℤ) : (6 : ℤ) ∣ (n - 1) * n * (n + 1) := by
  have key : ∀ x : ZMod 6, (x - 1) * x * (x + 1) = 0 := by decide
  exact_mod_cast dvd_zmod _ 6 (by push_cast; exact key _)

theorem d24 (n : ℤ) : (24 : ℤ) ∣ (n - 1) * n * (n + 1) * (n + 2) := by
  have key : ∀ x : ZMod 24, (x - 1) * x * (x + 1) * (x + 2) = 0 := by decide
  exact_mod_cast dvd_zmod _ 24 (by push_cast; exact key _)

theorem d4 (n : ℤ) : (4 : ℤ) ∣ n * n * (n * n - 5) := by
  have key : ∀ x : ZMod 4, x * x * (x * x - 5) = 0 := by decide
  exact_mod_cast dvd_zmod _ 4 (by push_cast; exact key _)

theorem chiL2 (S : SurfaceHRRData) : 2 * chiL S = S.L2 - S.LK + 2 * S.chiO := by
  obtain ⟨mm, hm⟩ := S.wu_parity
  unfold chiL; rw [hm]; omega

theorem U24 (S : SurfaceHRRData) (n : ℤ) :
    24 * universalChi S n =
      12 * chiL S * (chiL S + 1)
      - 12 * n * n * (S.L2 - S.LK)
      + 4 * n * (n * n - 1) * S.LK
      - (n - 1) * n * (n + 1) * (n + 2) * S.K2
      + 6 * n * n * (n * n - 5) * S.chiO := by
  obtain ⟨mm, hm⟩ := S.wu_parity
  obtain ⟨a, ha⟩ := two_dvd (chiL S)
  obtain ⟨b, hb⟩ := d6 n
  obtain ⟨e, he⟩ := d24 n
  obtain ⟨f, hf⟩ := d4 n
  have qa : chiL S * (chiL S + 1) / 2 = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  have qm : (S.L2 - S.LK) / 2 = mm := by rw [hm]; exact Int.mul_ediv_cancel_left _ two_ne_zero
  have qb : (n - 1) * n * (n + 1) / 6 = b := by rw [hb]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have qe : (n - 1) * n * (n + 1) * (n + 2) / 24 = e := by
    rw [he]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  have qf : n * n * (n * n - 5) / 4 = f := by rw [hf]; exact Int.mul_ediv_cancel_left _ (by norm_num)
  unfold universalChi
  rw [qa, qm, qb, qe, qf]
  linear_combination (-12) * ha + 12 * n * n * hm + (-4 * S.LK) * hb + S.K2 * he +
    (-6 * S.chiO) * hf

theorem sumNat_eq (n : ℕ) (f : ℕ → ℚ) : sumNat n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem s0 (n : ℕ) : sumNat n (fun _ => (1 : ℚ)) = n := by rw [sumNat_eq]; simp

theorem s1 (n : ℕ) : sumNat n (fun j => (j : ℚ)) = n * (n - 1) / 2 := by
  rw [sumNat_eq]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem s2 (A B R : ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℚ) * j * A + 2 * j * (R - j) * B) / 2 =
      ((n - 1) * n * (2 * n - 1) / 6) * (A - 2 * B) / 2 + R * B * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem symRk (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).rk = (r : ℚ) + 1 := by
  show sumNat (r + 1) _ = _; rw [s0]; push_cast; ring

theorem symC1K (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).c1K = ((r : ℚ) + 1) * r / 2 := by
  show sumNat (r + 1) _ = _; rw [s1]; push_cast; ring

theorem symC1L (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).c1L = 0 := rfl

theorem symCh2 (S : SurfaceHRRData) (r : ℕ) : (chSymOmega S r).ch2 =
    ((r : ℚ) * (r + 1) * (2 * r + 1) / 6) * (((S.K2 : ℚ) - 2 * S.c2) - 2 * S.c2) / 2 +
      (r : ℚ) * S.c2 * (((r : ℚ) + 1) * r / 2) := by
  show sumNat (r + 1) _ = _
  rw [sumNat_eq]
  refine (Finset.sum_congr (g := fun j : ℕ => ((j : ℚ) * j * ((S.K2 : ℚ) - 2 * S.c2) +
    2 * j * ((r : ℚ) - j) * S.c2) / 2) rfl (fun j hj => ?_)).trans ?_
  · have := Finset.mem_range.mp hj
    simp only
    rw [Nat.cast_sub (by omega)]
  · rw [s2]; push_cast; ring

theorem jump (S : SurfaceHRRData) (k : ℤ) :
    ((universalChi S k : ℚ) - universalChi S (k - 2)) = chiExcep S k := by
  have hU : ∀ n : ℤ, (universalChi S n : ℚ) = (12 * (chiL S : ℚ) * ((chiL S : ℚ) + 1)
      - 12 * n * n * ((S.L2 : ℚ) - S.LK) + 4 * n * (n * n - 1) * S.LK
      - (n - 1) * n * (n + 1) * (n + 2) * S.K2 + 6 * n * n * (n * n - 5) * S.chiO) / 24 := by
    intro n
    have := congrArg (Int.cast : ℤ → ℚ) (U24 S n)
    push_cast at this
    rw [eq_div_iff (by norm_num)]; linarith
  have hc : (chiL S : ℚ) = ((S.L2 : ℚ) - S.LK) / 2 + S.chiO := by
    have := congrArg (Int.cast : ℤ → ℚ) (chiL2 S)
    push_cast at this; linarith
  have hn : (S.K2 : ℚ) + S.c2 = 12 * S.chiO := by exact_mod_cast S.noether
  rw [hU, hU, hc]
  unfold chiExcep
  split_ifs with h1 h2
  · simp only [hrrSurface, chMul, tdSurface, chLine]
    rw [symRk, symC1K, symC1L, symCh2]
    have hr : (((-k).toNat : ℕ) : ℚ) = -(k : ℚ) := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ -k)
      exact_mod_cast this
    rw [hr]; push_cast
    linear_combination (-(k : ℚ) ^ 3 / 6 + (k : ℚ) ^ 2 / 2 - (k : ℚ) / 3) * hn
  · subst h2; push_cast; ring
  · simp only [hrrSurface, chMul, tdSurface, chLine]
    rw [symRk, symC1K, symC1L, symCh2]
    have hr : (((k - 2).toNat : ℕ) : ℚ) = (k : ℚ) - 2 := by
      have := Int.toNat_of_nonneg (by omega : 0 ≤ k - 2)
      exact_mod_cast this
    rw [hr]; push_cast
    linear_combination (-(k : ℚ) ^ 3 / 6 + (k : ℚ) ^ 2 / 2 - (k : ℚ) / 3) * hn

theorem hilb_eq (S : SurfaceHRRData) (H : HilbertTwoSystem S) (n : ℤ) :
    H.chiHilb n = universalChi S n := by
  have Jz : ∀ k, H.chiHilb k - H.chiHilb (k - 2) = universalChi S k - universalChi S (k - 2) := by
    intro k
    have h1 := H.equiv_jump k
    rw [← jump] at h1
    exact_mod_cast h1
  have base0 : H.chiHilb 0 = universalChi S 0 := by
    rw [H.chi_zero]; simp [universalChi]
  have base1 : H.chiHilb (-1) = universalChi S (-1) := by
    have e := U24 S (-1)
    have hc := chiL2 S
    have e2 : chiL S * (chiL S - 1) = chiL S * (chiL S + 1) - 2 * chiL S := by ring
    obtain ⟨a, ha⟩ := two_dvd (chiL S)
    rw [H.chi_neg_one, e2, ha]
    have : 24 * universalChi S (-1) = 24 * a - 24 * chiL S := by
      linear_combination e + 12 * ha + 12 * hc
    omega
  have up : ∀ m : ℕ, H.chiHilb m = universalChi S m ∧
      H.chiHilb ((m : ℤ) - 1) = universalChi S ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using base0, by simpa using base1⟩
    | succ m ih =>
      refine ⟨?_, by push_cast; simpa using ih.1⟩
      have := Jz ((m : ℤ) + 1)
      rw [show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by ring, ih.2] at this
      push_cast
      linarith
  have down : ∀ m : ℕ, H.chiHilb (-(m : ℤ)) = universalChi S (-(m : ℤ)) ∧
      H.chiHilb (-(m : ℤ) - 1) = universalChi S (-(m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using base0, by simpa using base1⟩
    | succ m ih =>
      refine ⟨by push_cast; rw [show -((m : ℤ) + 1) = -(m : ℤ) - 1 by ring]; exact ih.2, ?_⟩
      have := Jz (-(m : ℤ))
      rw [ih.1, show -(m : ℤ) - 2 = -((m : ℤ) + 1) - 1 by ring] at this
      push_cast
      linarith
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact (up m).1
  · exact (down m).1

end OMA.Sol185229

/-- Closed forms for the `sumNat` sums give `chiExcep` explicitly; the universal formula has exact
divisions (`2 ∣ c(c+1)`, `6`, `24`, `4` via `ZMod`), so `24·χ(n)` is a polynomial and
`χ(k) - χ(k-2) = chiExcep k` is a ring identity modulo Noether's formula; two-step induction in both
directions from `χ(0), χ(-1)` identifies every system with the universal formula, from which the
duality and the special cases follow by polynomial identities. -/
theorem OMA.solution : type_of% @OMA.S_mo_185229.main := by
  open OMA.S_mo_185229 OMA.Sol185229 in
  refine ⟨fun a b => ?_, fun S => ⟨?_, fun H n => ⟨hilb_eq S H n, by rw [hilb_eq S H n]; exact U24 S n⟩⟩,
    fun S => ⟨?_, fun H => ?_, fun T H HT h1 h2 h3 h4 n => ?_⟩, ⟨fun S H dS n h1 h2 => ?_,
    fun d => ⟨?_, fun S H h1 h2 h3 h4 => ?_⟩⟩, fun S H n h1 h2 h3 => ?_, fun S H n h1 h2 h3 => ?_⟩
  · -- integer bookkeeping
    obtain ⟨α, hα⟩ := two_dvd (a : ℤ)
    obtain ⟨β, hβ⟩ := two_dvd' (b : ℤ)
    obtain ⟨α', hα'⟩ := two_dvd' (a : ℤ)
    obtain ⟨β', hβ'⟩ := two_dvd (b : ℤ)
    have c1 : ((a : ℤ) - b) * ((a : ℤ) - b + 1) = 2 * (α + β - a * b) := by
      linear_combination hα + hβ
    have c2 : ((a : ℤ) - b) * ((a : ℤ) - b - 1) = 2 * (α' + β' - a * b) := by
      linear_combination hα' + hβ'
    simp only
    rw [hα, hβ, hα', hβ', c1, c2, Int.mul_ediv_cancel_left _ two_ne_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
      Int.mul_ediv_cancel_left _ two_ne_zero]
    refine ⟨by ring, by ring, ?_⟩
    have : 2 * (α + β - a * b + (α' + β' - a * b)) = 2 * (((a : ℤ) - b) * ((a : ℤ) - b)) := by
      linear_combination (-1 : ℤ) * hα - hβ - hα' - hβ'
    exact Int.eq_of_mul_eq_mul_left (by norm_num) this
  · refine ⟨⟨universalChi S, by simp [universalChi], ?_, fun k => by rw [← jump]; push_cast; ring⟩⟩
    have e := U24 S (-1)
    have hc := chiL2 S
    have e2 : chiL S * (chiL S - 1) = chiL S * (chiL S + 1) - 2 * chiL S := by ring
    obtain ⟨a, ha⟩ := two_dvd (chiL S)
    rw [e2, ha]
    have : 24 * universalChi S (-1) = 24 * a - 24 * chiL S := by
      linear_combination e + 12 * ha + 12 * hc
    omega
  · obtain ⟨mm, hm⟩ := S.wu_parity
    exact ⟨⟨S.chiO, S.K2, S.c2, S.noether, S.K2 - 2 * S.LK + S.L2, S.K2 - S.LK, ⟨mm, by linarith⟩⟩,
      rfl, rfl, rfl, rfl⟩
  · rw [hilb_eq S H, hilb_eq S H]
    have e1 := U24 S 1
    have e2 := U24 S (-1)
    have : 24 * universalChi S 1 = 24 * universalChi S (-1) := by linear_combination e1 - e2
    omega
  · rw [hilb_eq S H, hilb_eq T HT]
    have e1 := U24 S n
    have e2 := U24 T (-n)
    have hcS := chiL2 S
    have hcT := chiL2 T
    have hcc : chiL T = chiL S := by rw [h1, h3, h4] at hcT; linarith
    rw [hcc, h1, h2, h3, h4] at e2
    have : 24 * universalChi S n = 24 * universalChi T (-n) := by linear_combination e1 - e2
    omega
  · rw [hilb_eq S H]
    have e := U24 S n
    rw [h1, h2] at e
    linear_combination e
  · obtain ⟨q, hq⟩ := two_dvd d
    exact ⟨⟨1, 9, 3, by norm_num, d * d, -3 * d, ⟨q + d, by linear_combination hq⟩⟩, rfl, rfl, rfl, rfl⟩
  · have hc := chiL2 S
    rw [h1, h3, h4] at hc
    have F : ∀ n : ℤ, 8 * H.chiHilb n =
        (d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4) := by
      intro n
      have e := U24 S n
      rw [h1, h2, h3, h4] at e
      rw [hilb_eq S H]
      have : 3 * (8 * universalChi S n) =
          3 * ((d + n + 1) * (d + n + 2) * (d * d - 2 * d * n + 3 * d - n * n - 3 * n + 4)) := by
        linear_combination e + 3 * (2 * chiL S + (d * d + 3 * d + 2) + 2) * hc
      exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    refine ⟨F, ?_, ?_, ?_⟩
    · have h8 := F (-d)
      have h4 : 4 * ((d + 1) * (d + 2)) = 4 * (2 * H.chiHilb (-d)) := by linear_combination -h8
      rw [Int.eq_of_mul_eq_mul_left (by norm_num) h4, Int.mul_ediv_cancel_left _ two_ne_zero]
    · have h8 := F (-d - 1)
      have : 8 * H.chiHilb (-d - 1) = 8 * 0 := by linear_combination h8
      omega
    · have h8 := F (-d - 2)
      have : 8 * H.chiHilb (-d - 2) = 8 * 0 := by linear_combination h8
      omega
  · show 8 * H.chiHilb n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) ∧
      H.chiHilb n = (((S.L2 - 2 * n * n) / 2 + 3) * ((S.L2 - 2 * n * n) / 2 + 2)) / 2
    have hc := chiL2 S
    rw [h1, h3] at hc
    have e := U24 S n
    rw [h1, h2, h3] at e
    have h8 : 8 * H.chiHilb n = (S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4) := by
      rw [hilb_eq S H]
      have : 3 * (8 * universalChi S n) = 3 * ((S.L2 - 2 * n * n + 6) * (S.L2 - 2 * n * n + 4)) := by
        linear_combination e + 3 * (2 * chiL S + (S.L2 + 4) + 2) * hc
      exact Int.eq_of_mul_eq_mul_left (by norm_num) this
    obtain ⟨mm, hm⟩ := S.wu_parity
    rw [h3] at hm
    have hq : S.L2 - 2 * n * n = 2 * (mm - n * n) := by linarith
    refine ⟨h8, ?_⟩
    rw [hq, Int.mul_ediv_cancel_left _ two_ne_zero]
    rw [hq] at h8
    have h4 : 4 * ((mm - n * n + 3) * (mm - n * n + 2)) = 4 * (2 * H.chiHilb n) := by
      linear_combination -h8
    rw [Int.eq_of_mul_eq_mul_left (by norm_num) h4, Int.mul_ediv_cancel_left _ two_ne_zero]
  · have hc := chiL2 S
    rw [h1, h3] at hc
    have e := U24 S n
    rw [h1, h2, h3] at e
    rw [hilb_eq S H]
    have : 3 * (8 * universalChi S n) = 3 * (S.L2 * (S.L2 - 4 * n * n + 2)) := by
      linear_combination e + 3 * (2 * chiL S + S.L2 + 2) * hc
    exact Int.eq_of_mul_eq_mul_left (by norm_num) this
