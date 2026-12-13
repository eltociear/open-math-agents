import OMAStatements.S_mo_405376
import Mathlib

namespace OMA.P_mo_405376
open ArithmeticFunction

lemma term_le (σ : ℝ) (hσ : (1 / 2 : ℝ) ≤ σ) (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 3 ≤ k) :
    vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤
      (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 < Real.log p := Real.log_pos (by linarith)
  have hΛ : vonMangoldt (p ^ k) = Real.log p := by
    rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp]
  have hX1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hp.pos
  have hlogX : Real.log ((p ^ k : ℕ) : ℝ) = k * Real.log p := by
    rw [Nat.cast_pow, Real.log_pow]
  have hr : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ k = ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_pow_comm hp0.le]
  have hle : ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ σ :=
    Real.rpow_le_rpow_of_exponent_le hX1 hσ
  have hXpos : 0 < ((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hXσpos : 0 < ((p ^ k : ℕ) : ℝ) ^ σ := Real.rpow_pos_of_pos (by linarith) _
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  rw [hΛ, hlogX, inv_pow, hr]
  rw [div_le_iff₀ (mul_pos hXσpos (mul_pos (by linarith) hlog))]
  have h1 : 1 ≤ (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((p ^ k : ℕ) : ℝ) ^ σ := by
    rw [inv_mul_eq_div, le_div_iff₀ hXpos]
    linarith
  calc Real.log p = 1 * (1 * Real.log p) := by ring
    _ ≤ ((((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ * ((p ^ k : ℕ) : ℝ) ^ σ) * (k * Real.log p) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right hk1 hlog.le) (by linarith) (by linarith)
    _ = (((p ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (((p ^ k : ℕ) : ℝ) ^ σ * (k * Real.log p)) := by
        ring

lemma inner_le (σ : ℝ) (hσ : (1 / 2 : ℝ) ≤ σ) (p : ℕ) (hp : p.Prime) (M : ℕ) :
    ∑ k ∈ Finset.Ico 3 M,
      vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ)) ≤
      4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hrpos : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hr2 : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have hr43 : 4 / 3 ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    by_contra h
    push_neg at h
    nlinarith
  have hq0 : 0 ≤ ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := (inv_pos.2 hrpos).le
  have hq34 : ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ hrpos (by norm_num)]
    have e : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
    rw [e]
    exact hr43
  have hq3 : (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ 3 = ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    norm_num
  have hq3nn : 0 ≤ (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ 3 := pow_nonneg hq0 3
  calc ∑ k ∈ Finset.Ico 3 M,
        vonMangoldt (p ^ k) / (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ))
      ≤ ∑ k ∈ Finset.Ico 3 M, (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ k :=
        Finset.sum_le_sum (fun k hk => term_le σ hσ p hp k (Finset.mem_Ico.1 hk).1)
    _ ≤ (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ 3 / (1 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
        geom_sum_Ico_le_of_lt_one hq0 (by linarith)
    _ ≤ 4 * (((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) ^ 3 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_nonneg hq3nn (by linarith : (0 : ℝ) ≤ 3 / 4 - ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)]
    _ = 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hq3]

end OMA.P_mo_405376

open OMA.P_mo_405376 in
/-- Each term is at most p^(-k/2), the geometric sum over k ≥ 3 is at most 4 p^(-3/2), and the sum of n^(-3/2) converges. -/
theorem OMA.solution : type_of% @OMA.S_mo_405376.main := by
  refine ⟨4 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹, ?_⟩
  intro σ hσ N M
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.2 (by norm_num)
  calc ∑ p ∈ (Finset.range N).filter Nat.Prime,
        ∑ k ∈ Finset.Ico 3 M,
          ArithmeticFunction.vonMangoldt (p ^ k) /
            (((p ^ k : ℕ) : ℝ) ^ σ * Real.log ((p ^ k : ℕ) : ℝ))
      ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime, 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun p hp => inner_le σ hσ p (Finset.mem_filter.1 hp).2 M)
    _ = 4 * ∑ p ∈ (Finset.range N).filter Nat.Prime, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ 4 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ (fun n _ => by positivity)) (by norm_num)
