import OMAStatements.S_mo_364448
import Mathlib

namespace OMA.P_mo_364448

/-- Telescoping for an additive interval function. -/
theorem tele (F : ℝ → ℝ → ℝ) (hF : ∀ a b c, F a b + F b c = F a c) :
    ∀ (m : ℕ) (x : Fin (m + 1) → ℝ),
      ∑ i : Fin m, F (x i.castSucc) (x i.succ) = F (x 0) (x (Fin.last m)) := by
  intro m
  induction m with
  | zero =>
    intro x
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have h := hF (x 0) (x 0) (x 0)
    show 0 = F (x 0) (x 0)
    linarith
  | succ m ih =>
    intro x
    rw [Fin.sum_univ_castSucc]
    have h : ∑ i : Fin m, F (x i.castSucc.castSucc) (x i.castSucc.succ) =
        F (x 0) (x (Fin.last m).castSucc) := ih (fun i => x i.castSucc)
    rw [h, Fin.succ_last]
    exact hF _ _ _

end OMA.P_mo_364448

open OMA.P_mo_364448 in
/-- Reindex the sum along the permutation and telescope, using additivity of the interval integral over adjacent intervals. -/
theorem OMA.solution : type_of% @OMA.S_mo_364448.main := by
  constructor
  · intro m x κ σ hκ
    refine ⟨?_, ?_, ?_⟩
    · rw [Equiv.sum_comp σ (fun i => x i.succ - x i.castSucc)]
      exact tele (fun a b => b - a) (fun a b c => by ring) m x
    · rw [Equiv.sum_comp σ (fun i => ∫ s in x i.castSucc..x i.succ, κ s)]
      exact tele (fun a b => ∫ s in a..b, κ s) (fun a b c =>
        intervalIntegral.integral_add_adjacent_intervals (hκ.intervalIntegrable _ _)
          (hκ.intervalIntegrable _ _)) m x
    · rw [Equiv.sum_comp σ (fun i => ∫ s in x i.castSucc..x i.succ, |κ s|)]
      exact tele (fun a b => ∫ s in a..b, |κ s|) (fun a b c =>
        intervalIntegral.integral_add_adjacent_intervals (hκ.abs.intervalIntegrable _ _)
          (hκ.abs.intervalIntegrable _ _)) m x
  · intro m x c σ
    have h1 : ∀ i : Fin m, ∫ _s in x (σ i).castSucc..x (σ i).succ, c =
        c * (x (σ i).succ - x (σ i).castSucc) := by
      intro i
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    refine ⟨h1, ?_⟩
    rw [Finset.sum_congr rfl (fun i _ => h1 i), ← Finset.mul_sum,
      Equiv.sum_comp σ (fun i => x i.succ - x i.castSucc)]
    congr 1
    exact tele (fun a b => b - a) (fun a b c => by ring) m x
