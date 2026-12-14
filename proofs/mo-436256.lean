import OMAStatements.S_mo_436256
import Mathlib

namespace OMA.P_mo_436256

open scoped RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expansion of the squared norm of a weighted sum. -/
theorem norm_sq_sum {n : ℕ} (c : Fin n → ℝ) (v : Fin n → H) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ∑ j, c i * c j * ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  ring

/-- A sign-weighted double sum of a diagonal array is its trace. -/
theorem diag_sum {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ^ 2 = 1) (G : Fin n → Fin n → ℝ)
    (hG : ∀ i j, i ≠ j → G i j = 0) : ∑ i, ∑ j, c i * c j * G i j = ∑ i, G i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have := hc i
    rw [← pow_two, this, one_mul]
  · intro j _ hj
    rw [hG i j (Ne.symm hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Weighted version of the expansion. -/
theorem weighted {n m : ℕ} (c : Fin n → ℝ) (p : Fin m → ℝ) (d : Fin n → Fin m → H) :
    ∑ ω, p ω * ‖∑ i, c i • d i ω‖ ^ 2 =
      ∑ i, ∑ j, c i * c j * ∑ ω, p ω * ⟪d i ω, d j ω⟫ := by
  simp_rw [norm_sq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

end OMA.P_mo_436256

open OMA.P_mo_436256 in
open scoped RealInnerProductSpace in
/-- Expand the squared norms into double sums of inner products; orthogonality kills the off-diagonal terms and the signs square to one on the diagonal. -/
theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro H _ _ n ε hε
  have h1 : ∀ i : Fin n, ((fun _ => (1 : ℝ)) i) ^ 2 = 1 := fun i => one_pow 2
  constructor
  · intro d hd
    have e1 : ‖∑ i, ε i • d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      rw [norm_sq_sum, diag_sum ε hε _ hd]
      exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
    have e2 : ‖∑ i, d i‖ ^ 2 = ∑ i, ‖d i‖ ^ 2 := by
      have : ∑ i, d i = ∑ i, (fun _ => (1 : ℝ)) i • d i := by simp
      rw [this, norm_sq_sum, diag_sum _ h1 _ hd]
      exact Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
    exact ⟨e1, e1.trans e2.symm⟩
  · intro m p d hd
    have : ∀ ω, ∑ i, d i ω = ∑ i, (fun _ => (1 : ℝ)) i • d i ω := by intro ω; simp
    simp_rw [this]
    rw [weighted, weighted, diag_sum ε hε _ hd, diag_sum _ h1 _ hd]
