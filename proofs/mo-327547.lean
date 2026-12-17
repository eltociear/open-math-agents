import OMAStatements.S_mo_327547
import Mathlib

namespace OMA.P_mo_327547
open OMA.S_mo_327547

theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    show binom n n + binom n (n + 1) = 1
    rw [binom_self n, binom_succ_gt n (n + 1) (Nat.lt_succ_self n)]
where
  binom_succ_gt : ∀ n k : Nat, n < k → binom n k = 0
    | 0, 0, h => absurd h (Nat.lt_irrefl 0)
    | 0, _ + 1, _ => rfl
    | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, k + 1, h => by
      show binom n k + binom n (k + 1) = 0
      rw [binom_succ_gt n k (by omega), binom_succ_gt n (k + 1) (by omega)]

theorem ga (m : Nat) (x : Int) : gaSeries m x = (m : Int) * x := by
  induction m with
  | zero => simp [gaSeries]
  | succ m ih => simp only [gaSeries, ih]; push_cast; ring

theorem gm (m : Nat) (x : Int) : 1 + gmSeries m x = (1 + x) ^ m := by
  induction m with
  | zero => simp [gmSeries]
  | succ m ih =>
    have : gmSeries m x = (1 + x) ^ m - 1 := by linarith
    simp only [gmSeries, this]; ring

end OMA.P_mo_327547

open OMA.S_mo_327547 OMA.P_mo_327547 in
/-- Direct algebra; binom p p = 1 gives finite height, p ∣ p·[d=1] gives infinite height. -/
theorem OMA.solution : type_of% @OMA.S_mo_327547.main := by
  refine ⟨fun A B => ⟨?_, ?_, ?_⟩, fun m x => ⟨ga m x, gm m x⟩, fun p hp => ⟨?_, ?_⟩⟩
  · simp only [weierDelta, weierC4, weierC6]; ring
  · simp only [weierC4, weierC6]; constructor
    · rintro ⟨h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; subst h1; subst h2; simp
  · simp only [weierC4, weierDelta]; constructor
    · rintro ⟨h1, h2⟩
      have hA : A = 0 := by omega
      subst hA
      refine ⟨rfl, ?_⟩
      have : B ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · rintro ⟨h1, h2⟩; subst h1; subst h2; simp
  · refine ⟨1, le_refl _, ?_⟩
    simp only [pow_one, gmPSeriesCoeff, binom_self]
    rw [if_neg (by omega)]
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    omega
  · intro ⟨k, hk, h⟩
    apply h
    simp only [gaPSeriesCoeff]
    split_ifs <;> simp
