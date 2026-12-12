import OMAStatements.S_mo_430060
import Mathlib

namespace OMA.S_mo_430060.Pf
open OMA.S_mo_430060 Finset Filter Topology

lemma exp_rho_sum {n : ℕ} (z : Fin n → ℝ) :
    Real.exp (∑ i : Fin n, weylRho n i * z i) = ∏ i : Fin n, Real.exp (z i) ^ (n - 1 - i.val) := by
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [weylRho, Real.exp_nat_mul]

lemma L1 {n : ℕ} (x : Fin n → ℝ) :
    Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) := by
  rw [exp_rho_sum, weylDenom, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have : Real.exp (x i) ^ (n - 1 - i.val) = ∏ j ∈ Ioi i, Real.exp (x i) := by
    rw [Finset.prod_const, Fin.card_Ioi]
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_sub, mul_one, ← Real.exp_add]
  ring_nf

lemma L2 {n : ℕ} (x : Fin n → ℝ) :
    (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, weylRho n i * x (σ i))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) := by
  have h := Matrix.det_projVandermonde (fun _ => (1 : ℝ)) (fun i => Real.exp (x i))
  rw [Matrix.det_apply] at h
  simp only [one_mul, mul_one] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro σ _
  rw [exp_rho_sum, Units.smul_def, zsmul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Matrix.projVandermonde, Matrix.rectVandermonde, Fin.val_rev]
  congr 1
  omega

lemma L3 {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x (σ i)) - Real.exp (x (σ j))) =
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) := by
  rw [← L2 (fun i => x (σ i)), ← L2 x, Finset.mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
  apply Finset.sum_congr rfl
  intro τ _
  have key : Equiv.Perm.sign τ = Equiv.Perm.sign σ * Equiv.Perm.sign (σ * τ) := by
    rw [Equiv.Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [key]
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply]
  push_cast
  ring

lemma P_ne {n : ℕ} (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [sub_ne_zero]
  intro h
  have := hx (Real.exp_injective h)
  rw [Finset.mem_Ioi] at hj
  exact (ne_of_lt hj) this

lemma todd_div (d : ℝ) (hd : d ≠ 0) : toddFunc d / d = (1 - Real.exp (-d))⁻¹ := by
  have : 1 - Real.exp (-d) ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have := Real.exp_eq_one_iff (-d) |>.mp h.symm
    exact hd (by linarith)
  rw [toddFunc]; field_simp

lemma part1a (t : ℝ) (ht : t ≠ 0) : toddFunc t - toddFunc (-t) = t := by
  have h1 : 1 - Real.exp (-t) ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have := Real.exp_eq_one_iff (-t) |>.mp h.symm
    exact ht (by linarith)
  have h2 : 1 - Real.exp t ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have := Real.exp_eq_one_iff t |>.mp h.symm
    exact ht this
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  unfold toddFunc
  rw [neg_neg]
  field_simp
  linear_combination (-1 : ℝ) * he

lemma slope_lim : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have := ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).const_sub 1
    simpa using this
  have := hasDerivAt_iff_tendsto_slope.mp hd
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]; simp

lemma part1b : Tendsto toddFunc (𝓝[≠] 0) (𝓝 1) := by
  have := slope_lim.inv₀ one_ne_zero
  simp only [inv_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [toddFunc, inv_div]

lemma quad_lim : Tendsto (fun t : ℝ => (t - 1 + Real.exp (-t)) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have key : ∀ t : ℝ, |t| ≤ 1 → |(t - 1 + Real.exp (-t)) - t ^ 2 / 2| ≤ |t| ^ 3 := by
    intro t ht
    have h := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 3) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have e : |(t - 1 + Real.exp (-t)) - t ^ 2 / 2| = |Real.exp (-t) - (1 + -t + t ^ 2 / 2)| := by
      congr 1; ring
    rw [e]
    refine le_trans h ?_
    have : 0 ≤ |t| ^ 3 := by positivity
    nlinarith
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 ε, by positivity, ?_⟩
  intro t ht hdist
  rw [Real.dist_eq, sub_zero] at hdist
  have ht0 : t ≠ 0 := ht
  have h1 : |t| ≤ 1 := le_trans hdist.le (min_le_left _ _)
  have h2 : |t| < ε := lt_of_lt_of_le hdist (min_le_right _ _)
  have tp : 0 < t ^ 2 := by positivity
  rw [Real.dist_eq]
  have e : (t - 1 + Real.exp (-t)) / t ^ 2 - 1 / 2 = ((t - 1 + Real.exp (-t)) - t ^ 2 / 2) / t ^ 2 := by
    field_simp
  rw [e, abs_div, abs_of_pos tp, div_lt_iff₀ tp]
  calc _ ≤ |t| ^ 3 := key t h1
    _ = |t| * t ^ 2 := by rw [pow_succ, sq_abs, mul_comm]
    _ < ε * t ^ 2 := by gcongr

lemma part1c : Tendsto (fun t : ℝ => (toddFunc t - 1) / t) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have := quad_lim.mul part1b
  simp only [mul_one] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have h1 : 1 - Real.exp (-t) ≠ 0 := by
    rw [sub_ne_zero]; intro h
    have := Real.exp_eq_one_iff (-t) |>.mp h.symm
    exact ht0 (by linarith)
  unfold toddFunc
  field_simp
  ring

lemma part5a (m : ℕ) (a b : ℝ) (hab : a ≠ b) :
    Real.exp ((m : ℝ) * a) * (toddFunc (a - b) / (a - b)) +
      Real.exp ((m : ℝ) * b) * (toddFunc (b - a) / (b - a)) =
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) := by
  rw [todd_div _ (sub_ne_zero.mpr hab), todd_div _ (sub_ne_zero.mpr hab.symm)]
  have hA := Real.exp_pos a
  have hB := Real.exp_pos b
  have hAB : Real.exp a - Real.exp b ≠ 0 := by
    rw [sub_ne_zero]; exact fun h => hab (Real.exp_injective h)
  have e1 : 1 - Real.exp (-(a - b)) = (Real.exp a - Real.exp b) / Real.exp a := by
    rw [show -(a - b) = b - a by ring, Real.exp_sub]; field_simp
  have e2 : 1 - Real.exp (-(b - a)) = -(Real.exp a - Real.exp b) / Real.exp b := by
    rw [show -(b - a) = a - b by ring, Real.exp_sub]; field_simp; ring
  have hs : ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * a + ((m - k : ℕ) : ℝ) * b) =
      ∑ k ∈ Finset.range (m + 1), Real.exp a ^ k * Real.exp b ^ (m + 1 - 1 - k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
    congr 2
  have hg := geom_sum₂_mul (Real.exp a) (Real.exp b) (m + 1)
  rw [hs, e1, e2, Real.exp_nat_mul, Real.exp_nat_mul]
  have hsum := eq_div_of_mul_eq hAB hg
  rw [hsum]
  field_simp
  ring

lemma part5b (m : ℕ) :
    Tendsto (fun t : ℝ => Real.exp ((m : ℝ) * t) * (toddFunc t / t) + toddFunc (-t) / (-t))
      (𝓝[≠] 0) (𝓝 ((m : ℝ) + 1)) := by
  have hc : Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range (m + 1), Real.exp ((k : ℝ) * t + ((m - k : ℕ) : ℝ) * 0)) := by
    fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [mul_zero, add_zero, Real.exp_zero, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] at h0
  push_cast at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have := part5a m t 0 ht0
  simp only [sub_zero, zero_sub, mul_zero, add_zero, Real.exp_zero, one_mul] at this
  exact this.symm

end OMA.S_mo_430060.Pf

open OMA.S_mo_430060 OMA.S_mo_430060.Pf Finset in
/-- Todd identities by direct algebra/Taylor bounds; the Weyl-denominator identity is the
projective Vandermonde determinant in e^{x_i}; localization terms follow by sign-twisting. -/
theorem OMA.solution : type_of% @OMA.S_mo_430060.main := by
  have P3 : ∀ (n : ℕ) (x : Fin n → ℝ),
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * Real.exp (∑ i : Fin n, weylRho n i * x (σ i))) =
        Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x := by
    intro n x; rw [L2, L1]
  have P2a : ∀ (n : ℕ) (μ x : Fin n → ℝ), Function.Injective x →
      ∀ σ : Equiv.Perm (Fin n),
        toddLocalizationTerm μ x σ =
          ((Equiv.Perm.sign σ : ℝ) *
            Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i))) /
            (Real.exp (∑ i : Fin n, weylRho n i * x i) * weylDenom x) := by
    intro n μ x hx σ
    have hxσ : Function.Injective (fun i => x (σ i)) := hx.comp σ.injective
    set s : ℝ := (Equiv.Perm.sign σ : ℝ)
    have hs : s * s = 1 := by
      simp only [s]
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    set A := Real.exp (∑ i : Fin n, μ i * x (σ i))
    set Eσ := Real.exp (∑ i : Fin n, weylRho n i * x (σ i))
    set Dσ := weylDenom (fun i => x (σ i))
    have hP := P_ne x hx
    have hEDσ : Eσ * Dσ = s * ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) := by
      rw [L1 (fun i => x (σ i)), L3]
    have hDσ : Dσ ≠ 0 := by
      intro h; apply hP
      have : Eσ * Dσ = 0 := by rw [h, mul_zero]
      rw [hEDσ] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · rw [h1] at hs; simp at hs
      · exact h1
    have hT : toddLocalizationTerm μ x σ = A * Dσ⁻¹ := by
      rw [toddLocalizationTerm]
      congr 1
      simp only [Dσ, weylDenom]
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      apply todd_div
      rw [sub_ne_zero]
      intro h
      have := σ.injective (hx h)
      rw [Finset.mem_Ioi] at hj
      exact (ne_of_lt hj) this
    have hexp : Real.exp (∑ i : Fin n, (μ i + weylRho n i) * x (σ i)) = A * Eσ := by
      simp only [A, Eσ]
      rw [← Real.exp_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hT, hexp, L1, eq_div_iff hP]
    have hP' : ∏ i : Fin n, ∏ j ∈ Ioi i, (Real.exp (x i) - Real.exp (x j)) = s * (Eσ * Dσ) := by
      rw [hEDσ, ← mul_assoc, hs, one_mul]
    rw [hP']
    field_simp
  have P2b : ∀ (n : ℕ) (μ x : Fin n → ℝ), Function.Injective x →
      (∑ σ : Equiv.Perm (Fin n), toddLocalizationTerm μ x σ) = weylCharSum μ x := by
    intro n μ x hx
    rw [Finset.sum_congr rfl (fun σ _ => P2a n μ x hx σ), ← Finset.sum_div]
    rfl
  refine ⟨⟨part1a, part1b, part1c⟩, fun n μ x hx => ⟨P2a n μ x hx, P2b n μ x hx⟩, P3, ?_,
    fun m => ⟨part5a m, part5b m⟩⟩
  intro n x hx
  rw [P2b n _ x hx, weylCharSum, div_eq_one_iff_eq (by rw [L1]; exact P_ne x hx), ← P3 n x]
  apply Finset.sum_congr rfl
  intro σ _
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring
