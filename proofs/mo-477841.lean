import OMAStatements.S_mo_477841
import Mathlib

namespace OMA.P_mo_477841
open Filter Topology

lemma F1 (n : ℕ) : S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ) =
    ((2 * n).factorial : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp [S_mo_477841.pochhammer]
  | succ n ih =>
    have e : S_mo_477841.pochhammer (1 / 2) (n + 1) =
        S_mo_477841.pochhammer (1 / 2) n * (1 / 2 + (n : ℂ)) := by
      unfold S_mo_477841.pochhammer
      rw [Finset.prod_range_succ]
    have e2 : (2 * (n + 1)).factorial = (2 * n + 2) * ((2 * n + 1) * (2 * n).factorial) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [e, Nat.factorial_succ, e2]
    push_cast
    have e3 : S_mo_477841.pochhammer (1 / 2) n * (1 / 2 + (n : ℂ)) *
        (((n : ℂ) + 1) * (n.factorial : ℂ)) =
        (S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)) *
          ((1 / 2 + (n : ℂ)) * ((n : ℂ) + 1)) := by ring
    rw [e3, ih]
    field_simp
    ring

lemma D_ne (n : ℕ) : S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ) ≠ 0 := by
  rw [F1]
  exact div_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) (pow_ne_zero _ (by norm_num))

noncomputable def q (a : ℂ) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, (1 + (j : ℂ) / a)

lemma poch_eq (a : ℂ) (ha : a ≠ 0) (n : ℕ) : S_mo_477841.pochhammer a n = a ^ n * q a n := by
  unfold S_mo_477841.pochhammer q
  rw [show a ^ n = ∏ _j ∈ Finset.range n, a by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => by field_simp)

lemma term_eq (w a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    S_mo_477841.pochhammer a n / (S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)) *
      (-w ^ 2 / (4 * a)) ^ n =
    q a n * ((-w ^ 2 / 4) ^ n / (S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ))) := by
  rw [poch_eq a ha, show -w ^ 2 / (4 * a) = (-w ^ 2 / 4) / a by field_simp, div_pow]
  have h1 : a ^ n ≠ 0 := pow_ne_zero n ha
  have h2 := D_ne n
  field_simp

lemma q_norm (a : ℂ) (ha : 1 ≤ ‖a‖) (n : ℕ) : ‖q a n‖ ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    have e : q a (n + 1) = q a n * (1 + (n : ℂ) / a) := by
      unfold q
      rw [Finset.prod_range_succ]
    rw [e, norm_mul, Nat.factorial_succ]
    push_cast
    have h1 : ‖1 + (n : ℂ) / a‖ ≤ (n : ℝ) + 1 := by
      calc ‖1 + (n : ℂ) / a‖ ≤ ‖(1 : ℂ)‖ + ‖(n : ℂ) / a‖ := norm_add_le _ _
        _ = 1 + (n : ℝ) / ‖a‖ := by rw [norm_one, norm_div, Complex.norm_natCast]
        _ ≤ 1 + (n : ℝ) := by
          have := div_le_self (Nat.cast_nonneg (α := ℝ) n) ha
          linarith
        _ = n + 1 := by ring
    calc ‖q a n‖ * ‖1 + (n : ℂ) / a‖ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) :=
          mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = ((n : ℝ) + 1) * (n.factorial : ℝ) := by ring

lemma c_norm (w : ℂ) (n : ℕ) :
    (n.factorial : ℝ) *
      ‖(-w ^ 2 / 4) ^ n / (S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ))‖ ≤
    (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [F1]
  have h2n : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have e : ‖(-w ^ 2 / 4) ^ n / (((2 * n).factorial : ℂ) / 4 ^ n)‖ =
      (‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ) := by
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [norm_div, norm_pow, norm_div, norm_neg, norm_pow, norm_div, Complex.norm_natCast,
      norm_pow, h4]
    field_simp
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  rw [e]
  have hf : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
    have := Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add n n)
    rw [← two_mul] at this
    exact_mod_cast this
  have hX : (0 : ℝ) ≤ (‖w‖ ^ 2) ^ n := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h2n hn]
  have := mul_le_mul_of_nonneg_left hf hX
  linarith

end OMA.P_mo_477841

open Filter Topology

/-- (1/2)_n n! = (2n)!/4^n turns the 0F1 series into the cosine series; for the limit, each 1F1 term equals ∏_{j<n}(1 + j/a) times the 0F1 term, the product tends to 1 as a → ∞ and is bounded by n! for |a| ≥ 1, so Tannery's dominated convergence with bound |w|^{2n}/n! applies. -/
theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  have h0 : OMA.S_mo_477841.hyp0F1 (1 / 2) (-w ^ 2 / 4) = Complex.cos w := by
    unfold OMA.S_mo_477841.hyp0F1
    rw [← (Complex.hasSum_cos w).tsum_eq]
    refine tsum_congr (fun n => ?_)
    rw [OMA.P_mo_477841.F1, div_pow, neg_pow, ← pow_mul]
    field_simp
  refine ⟨h0, ?_⟩
  rw [← h0]
  unfold OMA.S_mo_477841.hyp0F1 OMA.S_mo_477841.hyp1F1
  have hev : ∀ᶠ a in cocompact ℂ, (1 : ℝ) ≤ ‖a‖ := by
    rw [← Metric.cobounded_eq_cocompact]
    exact eventually_cobounded_le_norm 1
  have hinv : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  refine tendsto_tsum_of_dominated_convergence
    (f := fun a n => OMA.S_mo_477841.pochhammer a n /
      (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)) * (-w ^ 2 / (4 * a)) ^ n)
    (g := fun n => (-w ^ 2 / 4) ^ n /
      (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)))
    (bound := fun n => (‖w‖ ^ 2) ^ n / (n.factorial : ℝ))
    (Real.summable_pow_div_factorial _) ?_ ?_
  · intro n
    have hq : Tendsto (fun a : ℂ => OMA.P_mo_477841.q a n) (cocompact ℂ)
        (𝓝 (∏ j ∈ Finset.range n, (1 + (j : ℂ) * 0))) := by
      apply tendsto_finsetProd
      intro j _
      simp only [div_eq_mul_inv]
      exact tendsto_const_nhds.add (hinv.const_mul _)
    have e1 : (∏ j ∈ Finset.range n, (1 + (j : ℂ) * 0)) = 1 := by simp
    rw [e1] at hq
    have h2 := hq.mul_const ((-w ^ 2 / 4) ^ n /
      (OMA.S_mo_477841.pochhammer (1 / 2) n * (n.factorial : ℂ)))
    rw [one_mul] at h2
    refine Tendsto.congr' ?_ h2
    filter_upwards [hev] with a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at ha
      linarith
    exact (OMA.P_mo_477841.term_eq w a ha0 n).symm
  · filter_upwards [hev] with a ha n
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [norm_zero] at ha
      linarith
    beta_reduce
    rw [OMA.P_mo_477841.term_eq w a ha0 n, norm_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (OMA.P_mo_477841.q_norm a ha n) (norm_nonneg _))
      (OMA.P_mo_477841.c_norm w n)
