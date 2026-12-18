import OMAStatements.S_mo_107947
import Mathlib.Tactic.IntervalCases
namespace OMA.P_mo_107947

theorem keySorted (d e f : ℕ) (h1 : 1 ≤ d) (hde : d ≤ e) (hef : e ≤ f)
    (h : e*f + d*f + d*e < d*e*f) : 42*(e*f + d*f + d*e) ≤ 41*(d*e*f) := by
  rcases Nat.lt_or_ge d 4 with hd | hd
  · interval_cases d
    · nlinarith
    · rcases Nat.lt_or_ge e 6 with he | he
      · interval_cases e <;> omega
      · have : 6 * f ≤ e * f := Nat.mul_le_mul_right f he
        nlinarith
    · rcases Nat.lt_or_ge e 4 with he | he
      · interval_cases e; omega
      · have : 4 * f ≤ e * f := Nat.mul_le_mul_right f he
        nlinarith
  · have h1' : 4*(e*f) ≤ d*(e*f) := Nat.mul_le_mul_right _ hd
    have h2' : 4*(d*f) ≤ e*(d*f) := Nat.mul_le_mul_right _ (le_trans hd hde)
    have h3' : 4*(d*e) ≤ f*(d*e) := Nat.mul_le_mul_right _ (le_trans hd (le_trans hde hef))
    ring_nf at h1' h2' h3' ⊢
    linarith

theorem keyNat (d e f : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f)
    (h : e*f + d*f + d*e < d*e*f) : 42*(e*f + d*f + d*e) ≤ 41*(d*e*f) := by
  ring_nf at h ⊢
  rcases le_total d e with h1 | h1 <;> rcases le_total e f with h2 | h2 <;>
    rcases le_total d f with h3 | h3
  all_goals first
    | (have := keySorted d e f (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)
    | (have := keySorted d f e (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)
    | (have := keySorted e d f (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)
    | (have := keySorted e f d (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)
    | (have := keySorted f d e (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)
    | (have := keySorted f e d (by omega) (by omega) (by omega) (by ring_nf; linarith)
       ring_nf at this; linarith)

theorem alpha_le (d e f : ℕ) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ha : OMA.S_mo_107947.alpha d e f < 0) : OMA.S_mo_107947.alpha d e f ≤ -1/42 := by
  unfold OMA.S_mo_107947.alpha at *
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hf' : (0:ℝ) < f := by exact_mod_cast hf
  have hpos : (0:ℝ) < d*e*f := by positivity
  have hsum : 1/(d:ℝ) + 1/e + 1/f = (e*f+d*f+d*e)/(d*e*f) := by
    field_simp
  rw [hsum] at ha ⊢
  have h1 : ((e*f+d*f+d*e : ℝ)) < d*e*f := by
    have : (e*f+d*f+d*e : ℝ)/(d*e*f) < 1 := by linarith
    rwa [div_lt_one hpos] at this
  have h2 : e*f+d*f+d*e < d*e*f := by exact_mod_cast h1
  have h3 := keyNat d e f hd he hf h2
  have h4 : 42*((e*f+d*f+d*e : ℝ)) ≤ 41*(d*e*f) := by exact_mod_cast h3
  have : (e*f+d*f+d*e : ℝ)/(d*e*f) ≤ 41/42 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

end OMA.P_mo_107947

open OMA.S_mo_107947 in
/-- The first series has terms ≥ 10C; for the estimate, 1/d+1/e+1/f<1 forces α ≤ -1/42 and 2^max ≤ 10^k forces d+e+f ≤ 12k, so it is ≤ C r^(d+e+f+k) with r = 999/1000, which is summable. -/
theorem OMA.solution : type_of% @OMA.S_mo_107947.main := by
  intro C hC
  set r : ℝ := 1 + (-1/1000) with hr
  have hr0 : 0 < r := by norm_num [hr]
  have hr1 : r < 1 := by norm_num [hr]
  have hbound : ∀ d e f k : ℕ, estimate C d e f k ≤ C * r ^ (d + e + f + k) := by
    intro d e f k
    unfold estimate
    split_ifs with hc
    · obtain ⟨hd, he, hf, ha, hk⟩ := hc
      have ha42 := OMA.P_mo_107947.alpha_le d e f hd he hf ha
      have h16 : 2 ^ max d (max e f) ≤ 2 ^ (4 * k) := by
        calc 2 ^ max d (max e f) ≤ 10 ^ k := hk
          _ ≤ 16 ^ k := Nat.pow_le_pow_left (by norm_num) k
          _ = 2 ^ (4 * k) := by rw [pow_mul]; norm_num
      have hmax := (Nat.pow_le_pow_iff_right (by norm_num)).1 h16
      have hsum : d + e + f + k ≤ 13 * k := by
        have := le_max_left d (max e f)
        have := le_max_right d (max e f)
        have := le_max_left e f
        have := le_max_right e f
        omega
      have hpow : (10:ℝ) ^ ((k:ℝ) * alpha d e f) = ((10:ℝ) ^ alpha d e f) ^ k := by
        rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hA : (10:ℝ) ^ alpha d e f ≤ (10:ℝ) ^ (-1/42 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ha42
      have hB : (10:ℝ) ^ (-1/42 : ℝ) ≤ r ^ 13 := by
        have hb1 : ((10:ℝ) ^ (-1/42 : ℝ)) ^ 42 = 1/10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num [Real.rpow_neg_one]
        have hb2 : (1:ℝ)/10 ≤ (r ^ 13) ^ 42 := by
          rw [← pow_mul]
          have := one_add_mul_le_pow (a := (-1/1000 : ℝ)) (by norm_num) 546
          rw [hr, show 13 * 42 = 546 by norm_num]
          calc (1:ℝ)/10 ≤ 1 + (546:ℕ) * (-1/1000 : ℝ) := by norm_num
            _ ≤ _ := this
        rw [← hb1] at hb2
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hb2
      rw [hpow]
      apply mul_le_mul_of_nonneg_left _ hC.le
      calc ((10:ℝ) ^ alpha d e f) ^ k ≤ (r ^ 13) ^ k :=
            pow_le_pow_left₀ (by positivity) (hA.trans hB) k
        _ = r ^ (13 * k) := by rw [← pow_mul]
        _ ≤ r ^ (d + e + f + k) := pow_le_pow_of_le_one hr0.le hr1.le hsum
    · exact mul_nonneg hC.le (pow_nonneg hr0.le _)
  refine ⟨?_, ⟨r, hr0, hr1, hbound⟩, ?_⟩
  · intro hs
    have hg : ∀ n : ℕ, 10 * C ≤ 10 * C / (1 - (10 : ℝ) ^ alpha 4 4 (n + 3)) := by
      intro n
      have ha : alpha 4 4 (n + 3) < 0 := by
        unfold alpha
        push_cast
        have : 1 / ((n:ℝ) + 3) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
        linarith
      have h1 : (10 : ℝ) ^ alpha 4 4 (n + 3) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha
      have h2 : 0 < (10 : ℝ) ^ alpha 4 4 (n + 3) := Real.rpow_pos_of_pos (by norm_num) _
      exact le_div_self (by linarith) (by linarith) (by linarith)
    have h10 : (0:ℝ) < 10 * C := by linarith
    obtain ⟨n, hn⟩ := (hs.tendsto_atTop_zero.eventually (gt_mem_nhds h10)).exists
    linarith [hg n]
  · have hG : Summable (fun n : ℕ => ‖r ^ n‖) := by
      simpa [Real.norm_eq_abs, abs_of_pos hr0] using
        summable_geometric_of_lt_one hr0.le hr1
    have hS2 := summable_mul_of_summable_norm hG hG
    have hS2n : Summable (fun x : ℕ × ℕ => ‖r ^ x.1 * r ^ x.2‖) := by
      simpa [Real.norm_eq_abs] using hS2.abs
    have hS3 := summable_mul_of_summable_norm hG hS2n
    have hS3n : Summable (fun x : ℕ × ℕ × ℕ => ‖r ^ x.1 * (r ^ x.2.1 * r ^ x.2.2)‖) := by
      simpa [Real.norm_eq_abs] using hS3.abs
    have hS4 := summable_mul_of_summable_norm hG hS3n
    have hS : Summable (fun p : ℕ × ℕ × ℕ × ℕ =>
        C * r ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) := by
      refine (hS4.mul_left C).congr ?_
      intro p
      simp only [pow_add]
      ring
    refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => hbound _ _ _ _) hS
    unfold estimate
    split_ifs
    · exact mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
    · exact le_rfl
