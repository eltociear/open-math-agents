import OMAStatements.S_mo_99632
import Mathlib

namespace OMA.P_mo_99632
open OMA.S_mo_99632

lemma finSum_eq : ∀ {n : ℕ} (f : Fin n → ℤ), finSum f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, ← finSum_eq]
    rfl

lemma fiber {n₁ n₂ : ℕ} (φ : Fin n₁ → Fin n₂) (F : Fin n₁ → Fin n₂ → ℤ) :
    ∑ P, F P (φ P) = ∑ Q, ∑ P, (if φ P = Q then F P Q else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

end OMA.P_mo_99632

open OMA.S_mo_99632 OMA.P_mo_99632 in
/-- Rewrite `finSum` as a Finset sum and decompose sums over `Fin n₁` along the fibers of `φ`;
the C₅ and ℤ×ℤ parts are explicit computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_99632.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n₁ n₂ M
    have hfib : ∀ Q, ∑ P, (if M.toFun P = Q then (M.ram P : ℤ) else 0) = M.deg := by
      intro Q; rw [← finSum_eq]; exact M.fiber_deg Q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro D₁
      simp only [divDeg, pushDiv, finSum_eq]
      rw [fiber M.toFun (fun P _ => D₁ P)]
    · intro P P₀ Q
      simp only [pushDiv, deltaDiv, finSum_eq]
      have h : ∀ R : Fin n₁, (∑ i, if M.toFun i = Q then
          ((if i = R then (1 : ℤ) else 0)) else 0) = if Q = M.toFun R then 1 else 0 := by
        intro R
        rw [Finset.sum_eq_single R]
        · simp [eq_comm]
        · intro b _ hb; simp [hb]
        · simp
      rw [← h P, ← h P₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      split_ifs <;> simp
    · intro D₂
      simp only [divDeg, pullDiv, finSum_eq]
      rw [fiber M.toFun (fun P Q => (M.ram P : ℤ) * D₂ Q), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [← hfib Q, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      split_ifs <;> ring
    · intro D₂ Q
      simp only [pushDiv, pullDiv, finSum_eq]
      rw [← hfib Q, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      split_ifs with h
      · rw [h]
      · simp
    · intro D₁ f
      simp only [divPair, pushDiv, finSum_eq]
      rw [fiber M.toFun (fun P Q => D₁ P * f Q)]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      split_ifs <;> simp
    · intro D₂ g
      simp only [divPair, pullDiv, traceFun, finSum_eq]
      rw [fiber M.toFun (fun P Q => (M.ram P : ℤ) * D₂ Q * g P)]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      split_ifs <;> ring
  · intro n σ σInv h1 h2 D i
    simp only [pullDiv, pushDiv, finSum_eq]
    rw [Finset.sum_eq_single (σ i)]
    · simp [h1]
    · intro b _ hb
      rw [if_neg]
      intro hc
      apply hb
      rw [← hc, h2]
    · simp
  · refine ⟨fun i => if i = 1 then 1 else if i = 0 then -1 else 0, by decide, ?_⟩
    rintro ⟨_, q, hq⟩
    have : c5Moment (pullDiv c5Mul2 (fun _ => 1)
        (fun i : Fin 5 => if i = 1 then 1 else if i = 0 then -1 else 0)) -
      c5Moment (pushDiv c5Mul2
        (fun i : Fin 5 => if i = 1 then 1 else if i = 0 then -1 else 0)) = 1 := by decide
    omega
  · intro v; simp only [phiShear, phiDual]; ext <;> ring
  · intro v; simp only [phiShear, phiDual]; ext <;> ring
  · exact ⟨(1, 0), by decide⟩
