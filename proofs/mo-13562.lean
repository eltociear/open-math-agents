import OMAStatements.S_mo_13562
import Mathlib

namespace OMA.P_mo_13562
open MeasureTheory

lemma geom (u : ℝ) (hu : 0 < u) :
    ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) = Real.exp (-u) / (1 - Real.exp (-u)) := by
  have hr : Real.exp (-u) < 1 := (Real.exp_lt_exp.2 (by linarith : -u < 0)).trans_eq Real.exp_zero
  have h0 : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have e : ∀ n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) * u)) = Real.exp (-u) * Real.exp (-u) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one h0 hr, div_eq_mul_inv]

lemma gammaInt (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t) * t ^ (k - 1) = Real.Gamma k * c ^ (-k) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hk hc
  have e : (fun t : ℝ => Real.exp (-c * t) * t ^ (k - 1)) =
      fun t => t ^ (k - 1) * Real.exp (-(c * t)) := by
    funext t
    rw [neg_mul, mul_comm]
  rw [e, h, one_div, Real.inv_rpow hc.le, Real.rpow_neg hc.le, mul_comm]

lemma integrable_F (c k : ℝ) (hc : 0 < c) (hk : 0 < k) :
    Integrable (fun t : ℝ => Real.exp (-c * t) * t ^ (k - 1)) (volume.restrict (Set.Ioi 0)) := by
  apply Integrable.of_integral_ne_zero
  rw [gammaInt c k hc hk]
  exact (mul_pos (Real.Gamma_pos_of_pos hk) (Real.rpow_pos_of_pos hc _)).ne'

lemma summ (a k : ℝ) (ha : 0 < a) (hk : 1 < k) :
    Summable (fun n : ℕ => (a * ((n + 1 : ℕ) : ℝ)) ^ (-k)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-k)) := Real.summable_nat_rpow.2 (by linarith)
  have h2 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-k)) := (summable_nat_add_iff 1).2 h1
  exact (summable_congr (fun n => Real.mul_rpow ha.le (Nat.cast_nonneg _))).2 (h2.mul_left _)

lemma shintani (a k : ℝ) (ha : 0 < a) (hk : 1 < k) :
    ∑' n : ℕ, (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
      (Real.Gamma k)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
  have hk0 : 0 < k := by linarith
  have hΓ : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk0
  have hc : ∀ n : ℕ, 0 < a * ((n + 1 : ℕ) : ℝ) := fun n => mul_pos ha (by positivity)
  have hint : ∀ n : ℕ, Integrable
      (fun t : ℝ => Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1))
      (volume.restrict (Set.Ioi 0)) := fun n => integrable_F _ k (hc n) hk0
  have hval : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1) =
        Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) := fun n => gammaInt _ k (hc n) hk0
  have hnorm : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ),
      ‖Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1)‖ =
        Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) := by
    intro n
    rw [← hval n]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    exact Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht0.le _))
  have hsum : Summable (fun n : ℕ => ∫ t in Set.Ioi (0 : ℝ),
      ‖Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1)‖) :=
    (summable_congr hnorm).2 ((summ a k ha hk).mul_left _)
  have hs := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  have hpt : ∫ t in Set.Ioi (0 : ℝ),
      ∑' n : ℕ, Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    show ∑' n : ℕ, Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) * t ^ (k - 1) =
      (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1)
    rw [tsum_mul_right]
    have g := geom (a * t) (mul_pos ha ht0)
    have e : ∀ n : ℕ, Real.exp (-(a * ((n + 1 : ℕ) : ℝ)) * t) =
        Real.exp (-(((n + 1 : ℕ) : ℝ) * (a * t))) := by
      intro n
      congr 1
      ring
    rw [tsum_congr e, g, neg_mul]
  have h5 : ∑' n : ℕ, Real.Gamma k * (a * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-a * t) / (1 - Real.exp (-a * t))) * t ^ (k - 1) := by
    rw [← hpt]
    refine Eq.trans ?_ hs
    exact tsum_congr (fun n => (hval n).symm)
  rw [← h5, tsum_mul_left, ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul]

end OMA.P_mo_13562

open OMA.P_mo_13562 in
/-- Swap the finite sums, sum the geometric series, use the Gamma integral formula, exchange sum and integral for the nonnegative Gamma-type terms, and pull constants out of the p-series. -/
theorem OMA.solution : type_of% @OMA.S_mo_13562.main := by
  refine ⟨?_, geom, gammaInt, shintani, ?_⟩
  · intro m A t n
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro m a k ha hk
    have e : ∀ j : Fin m, ∑' n : ℕ, (a j * ((n + 1 : ℕ) : ℝ)) ^ (-k) =
        a j ^ (-k) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-k) := by
      intro j
      rw [← tsum_mul_left]
      exact tsum_congr (fun n => Real.mul_rpow (ha j).le (Nat.cast_nonneg _))
    rw [Finset.prod_congr rfl (fun j _ => e j), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
