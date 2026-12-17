import OMAStatements.S_mo_450345
import Mathlib

namespace OMA.P_mo_450345
open OMA.S_mo_450345

theorem barinv_negdeg (f : Laurent) (h1 : isBarInv f) (h2 : isNegDeg f) : f = lZero := by
  funext k
  simp only [lZero]
  rcases le_or_gt 0 k with hk | hk
  · exact h2 k hk
  · have := congrFun h1 k
    simp only [lBar] at this
    rw [← this]; exact h2 (-k) (by omega)

theorem vanish (barM : (Nat → Laurent) → (Nat → Laurent)) (n : Nat) (x : Nat → Laurent)
    (hM : isUpperTriBar barM) (hx : barM x = x) (hn : ∀ j, n ≤ j → x j = lZero)
    (hneg : ∀ j, isNegDeg (x j)) : ∀ j, x j = lZero := by
  have key : ∀ t : Nat, ∀ j, n - t ≤ j → x j = lZero := by
    intro t
    induction t with
    | zero => intro j hj; exact hn j (by omega)
    | succ t ih =>
      intro j hj
      by_cases hjt : n - t ≤ j
      · exact ih j hjt
      · have hj' : j = n - (t + 1) := by omega
        have hb := hM.2 x j (fun j' hj' => ih j' (by omega))
        rw [hx] at hb
        exact barinv_negdeg _ hb.symm (hneg j)
  intro j
  exact key n j (by omega)

end OMA.P_mo_450345

open OMA.S_mo_450345 OMA.P_mo_450345 in
/-- Pointwise Laurent algebra; downward induction using upper-triangularity; difference of two canonical elements vanishes; SL2 by coefficient comparison. -/
theorem OMA.solution : type_of% @OMA.S_mo_450345.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, vanish, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f; funext k; simp [lBar]
  · intro f g; funext k; simp [lBar, lAdd]
  · intro f; funext k; simp [lBar, lNeg]
  · funext k; simp [lBar, lOne]
  · intro d f; funext k; simp [lBar, lShift]; ring_nf
  · intro k _; rfl
  · intro f g hf hg k hk; simp [lAdd, hf k hk, hg k hk]
  · intro f hf k hk; simp [lNeg, hf k hk]
  · intro d f _ hf k hk; simp only [lShift]; exact hf _ (by omega)
  · exact barinv_negdeg
  · intro barM i b1 b2 hM h1 h2 j
    have hd := vanish barM (i + 1) (vSub b1 b2) hM
      (by rw [hM.1, h1.1, h2.1])
      (by intro j hj
          rcases Nat.lt_or_ge i j with hij | hij
          · funext k; simp [vSub, lSub, lAdd, lNeg, h1.2.2.1 j hij, h2.2.2.1 j hij, lZero]
          · have : j = i := by omega
            subst this
            funext k; simp [vSub, lSub, lAdd, lNeg, h1.2.1, h2.2.1, lZero])
      (by intro j k hk
          rcases Nat.lt_or_ge j i with hij | hij
          · simp [vSub, lSub, lAdd, lNeg, h1.2.2.2 j hij k hk, h2.2.2.2 j hij k hk]
          · rcases Nat.lt_or_ge i j with hij' | hij'
            · simp [vSub, lSub, lAdd, lNeg, h1.2.2.1 j hij', h2.2.2.1 j hij', lZero]
            · have : j = i := by omega
              subst this
              simp [vSub, lSub, lAdd, lNeg, h1.2.1, h2.2.1])
      j
    funext k
    have := congrFun hd k
    simp [vSub, lSub, lAdd, lNeg, lZero] at this
    omega
  · intro x
    refine Prod.ext ?_ ?_
    · funext k; simp [barSL2, lAdd, lSub, lNeg, lBar, lShift]; ring_nf
    · funext k; simp [barSL2, lBar]
  · refine Prod.ext ?_ ?_
    · funext k; simp [barSL2, lAdd, lSub, lNeg, lBar, lShift, lOne, lZero]
    · funext k; simp [barSL2, lBar, lZero]
  · refine Prod.ext ?_ ?_
    · funext k
      simp only [barSL2, lAdd, lSub, lNeg, lBar, lShift, lOne]
      split_ifs <;> omega
    · funext k; simp [barSL2, lBar, lOne]
  · intro k hk; simp only [lShift, lOne]; split_ifs <;> omega
  · intro p hp H
    have h := congrArg Prod.fst H
    funext k
    have hk := congrFun h (-k)
    simp only [barSL2, lAdd, lSub, lNeg, lBar, lShift, lOne] at hk ⊢
    rcases le_or_gt 0 k with h0 | h0
    · rw [hp k h0]; split_ifs <;> omega
    · have := hp (-k) (by omega)
      simp only [neg_neg] at hk
      split_ifs at hk ⊢ <;> omega
