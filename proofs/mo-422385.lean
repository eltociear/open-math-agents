import OMAStatements.S_mo_422385
import Mathlib

namespace OMA.P_mo_422385
open OMA.S_mo_422385

theorem toInvLim_eq_iff (W : CompletionTower) (x : W.X) (s : InvLim W) :
    toInvLim W x = s ↔ ∀ n, W.κ n x = s.val n := by
  constructor
  · intro h n; rw [← h]; rfl
  · intro h; apply Subtype.ext; funext n; exact h n

theorem toInvLim_eq_iff' (W : CompletionTower) (x y : W.X) :
    toInvLim W x = toInvLim W y ↔ ∀ n, W.κ n x = W.κ n y :=
  toInvLim_eq_iff W x (toInvLim W y)

theorem iterBr_zero (A : ShiftedLieAlg) (x : A.L) (n : Nat) (hn : 2 ≤ n) :
    iterBr A x n = A.zero := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with h | h
    · obtain rfl : m = 1 := by omega
      apply A.no_3_torsion
      exact A.jacobi x x x
    · show A.br x (iterBr A x m) = A.zero
      rw [ih h, A.br_zero_right]

end OMA.P_mo_422385

open OMA.S_mo_422385 OMA.P_mo_422385 in
/-- Unfold the inverse limit as compatible sequences; stabilization lifts via injective projections; Jacobi at x,x,x plus no 3-torsion kills [x,[x,x]]; the constant-1 sequence has no finitely supported preimage. -/
theorem OMA.solution : type_of% @OMA.S_mo_422385.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨fun A x n hn => iterBr_zero A x n hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro W
    simp only [toInvLim_eq_iff']
  · intro W
    simp only [toInvLim_eq_iff']
    simp only [toInvLim_eq_iff]
  · intro W N hinj hsurj hproj
    refine ⟨fun x y h => hinj x y ((toInvLim_eq_iff' W x y).1 h N), fun s => ?_⟩
    obtain ⟨x, hx⟩ := hsurj (s.val N)
    refine ⟨x, (toInvLim_eq_iff W x s).2 ?_⟩
    have up : ∀ k, W.κ (N + k) x = s.val (N + k) := by
      intro k
      induction k with
      | zero => exact hx
      | succ k ih =>
        apply hproj (N + k) (by omega)
        show W.proj (N + k) (W.κ (N + k + 1) x) = W.proj (N + k) (s.val (N + k + 1))
        rw [W.compat, ih, s.property]
    have down : ∀ k, k ≤ N → W.κ (N - k) x = s.val (N - k) := by
      intro k
      induction k with
      | zero => intro _; exact hx
      | succ k ih =>
        intro hk
        have e : N - k = (N - (k + 1)) + 1 := by omega
        have := ih (by omega)
        rw [e] at this
        rw [← W.compat, this, s.property]
    intro n
    rcases le_total N n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact up k
    · have := down (N - n) (by omega)
      rwa [show N - (N - n) = n by omega] at this
  · intro c hc B
    refine ⟨(B + 1).toNat, fun n hn => ?_⟩
    simp only [connBoundGen, Int.ofNat_eq_natCast]
    have : (B + 1) ≤ (n : Int) := by omega
    nlinarith
  · intro c
    constructor
    · intro h
      by_contra hc
      obtain ⟨N, hN⟩ := h 1
      have := hN N le_rfl
      simp only [connBoundLie, Int.ofNat_eq_natCast] at this
      have h0 : (0 : Int) ≤ N := by omega
      nlinarith
    · intro hc B
      refine ⟨B.toNat, fun n hn => ?_⟩
      simp only [connBoundLie, Int.ofNat_eq_natCast]
      have : B ≤ (n : Int) := by omega
      nlinarith
  · rfl
  · intro h
    change ((0 : Int), (1 : Int)) = ((0 : Int), (0 : Int)) at h
    simp at h
  · intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_ge m 2 with h | h
      · obtain rfl : m = 1 := by omega
        rfl
      · show freeSLieOne.br _ (iterBr freeSLieOne _ m) = _
        rw [ih h]; rfl
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    apply Subtype.ext
    funext k
    have := congrArg (fun s => s.val (k + 1) ⟨k, Nat.lt_succ_self k⟩) h
    exact this
  · intro h
    obtain ⟨⟨x, N, hN⟩, hx⟩ := h ⟨fun _ _ => 1, fun _ => rfl⟩
    have := congrArg (fun s => s.val (N + 1) ⟨N, Nat.lt_succ_self N⟩) hx
    simp only [toInvLim, polyTruncTower] at this
    rw [hN N le_rfl] at this
    exact absurd this (by decide)
