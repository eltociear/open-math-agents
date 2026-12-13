import OMAStatements.S_mo_296200
import Mathlib

namespace OMA.P_mo_296200
open Real Set Filter Topology

/-! ### Part 2 -/

lemma part2 (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) (f f' f'' : ℝ → ℝ)
    (hf : ∀ r : ℝ, HasDerivAt f (f' r) r) (hf' : ∀ r : ℝ, HasDerivAt f' (f'' r) r)
    (f0 : f 0 = 0) (f'0 : f' 0 = 1) (hcone : ∀ r : ℝ, ε ≤ r → f r = a * Real.sinh r) :
    ¬ (∀ r ∈ Set.Ioo 0 ε, f r ≤ f'' r) := by
  intro h
  have hfε : f' ε = a * cosh ε := by
    have h1 : HasDerivWithinAt f (f' ε) (Ici ε) ε := (hf ε).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r => a * sinh r) (a * cosh ε) (Ici ε) ε :=
      ((Real.hasDerivAt_sinh ε).const_mul a).hasDerivWithinAt
    have h3 : HasDerivWithinAt f (a * cosh ε) (Ici ε) ε :=
      h2.congr (fun x hx => hcone x hx) (hcone ε le_rfl)
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici ε) h1 h3
  have hW : ∀ r, HasDerivAt (fun x => f' x * sinh x - f x * cosh x)
      ((f'' r - f r) * sinh r) r := by
    intro r
    have := ((hf' r).mul (Real.hasDerivAt_sinh r)).sub ((hf r).mul (Real.hasDerivAt_cosh r))
    exact this.congr_deriv (by ring)
  have hU : ∀ r, HasDerivAt (fun x => f' x * sinh (ε - x) + f x * cosh (ε - x))
      ((f'' r - f r) * sinh (ε - r)) r := by
    intro r
    have hs : HasDerivAt (fun x => sinh (ε - x)) (cosh (ε - r) * (0 - 1)) r :=
      ((hasDerivAt_const r ε).sub (hasDerivAt_id r)).sinh
    have hc : HasDerivAt (fun x => cosh (ε - x)) (sinh (ε - r) * (0 - 1)) r :=
      ((hasDerivAt_const r ε).sub (hasDerivAt_id r)).cosh
    have := ((hf' r).mul hs).add ((hf r).mul hc)
    exact this.congr_deriv (by ring)
  have hmono : MonotoneOn (fun x => f' x * sinh x - f x * cosh x) (Icc 0 ε) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
    · exact fun x _ => (hW x).continuousAt.continuousWithinAt
    · exact fun x _ => (hW x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hW x).deriv]
      exact mul_nonneg (sub_nonneg.2 (h x hx)) (Real.sinh_pos_iff.2 hx.1).le
  have hW0 : f' 0 * sinh 0 - f 0 * cosh 0 = 0 := by rw [Real.sinh_zero, f0]; ring
  have hWε : f' ε * sinh ε - f ε * cosh ε = 0 := by rw [hfε, hcone ε le_rfl]; ring
  have hWz : ∀ r ∈ Icc (0 : ℝ) ε, f' r * sinh r - f r * cosh r = 0 := by
    intro r hr
    have h1 := hmono (left_mem_Icc.2 hε.le) hr hr.1
    have h2 := hmono hr (right_mem_Icc.2 hε.le) hr.2
    simp only at h1 h2
    linarith
  have heq : ∀ r ∈ Ioo (0 : ℝ) ε, f'' r - f r = 0 := by
    intro r hr
    have hev : (fun x => f' x * sinh x - f x * cosh x) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact hWz x (Ioo_subset_Icc_self hx)
    have h1 : HasDerivAt (fun x => f' x * sinh x - f x * cosh x) 0 r :=
      (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
    have h2 := (hW r).unique h1
    have h3 : sinh r ≠ 0 := (Real.sinh_pos_iff.2 hr.1).ne'
    exact (mul_eq_zero.1 h2).resolve_right h3
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope
    (fun x => f' x * sinh (ε - x) + f x * cosh (ε - x))
    (fun r => (f'' r - f r) * sinh (ε - r)) hε
    (fun x _ => (hU x).continuousAt.continuousWithinAt) (fun x _ => hU x)
  rw [heq c hc, zero_mul] at hcs
  have h4 := hcs.symm
  rw [div_eq_zero_iff] at h4
  have h5 : (f' ε * sinh (ε - ε) + f ε * cosh (ε - ε)) -
      (f' 0 * sinh (ε - 0) + f 0 * cosh (ε - 0)) = 0 := by
    rcases h4 with h4 | h4
    · exact h4
    · linarith
  rw [sub_self, Real.sinh_zero, Real.cosh_zero, sub_zero, f0, f'0, hcone ε le_rfl] at h5
  have h6 : 0 < sinh ε := Real.sinh_pos_iff.2 hε
  nlinarith

/-! ### Part 1 -/

lemma exists_alpha (A B a : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : 1 < a) :
    ∃ α, 0 < α ∧ A * α ^ 2 + 2 * B * α = a ^ 2 - 1 := by
  have ha2 : 0 < a ^ 2 - 1 := by nlinarith
  have hAa : 0 < A * (a ^ 2 - 1) := mul_pos hA ha2
  have hpos : 0 ≤ B ^ 2 + A * (a ^ 2 - 1) := by positivity
  have hs : √(B ^ 2 + A * (a ^ 2 - 1)) ^ 2 = B ^ 2 + A * (a ^ 2 - 1) := Real.sq_sqrt hpos
  have hsB : B < √(B ^ 2 + A * (a ^ 2 - 1)) := (Real.lt_sqrt hB.le).2 (by linarith)
  refine ⟨(√(B ^ 2 + A * (a ^ 2 - 1)) - B) / A, div_pos (sub_pos.2 hsB) hA, ?_⟩
  have e : A * ((√(B ^ 2 + A * (a ^ 2 - 1)) - B) / A) ^ 2 +
      2 * B * ((√(B ^ 2 + A * (a ^ 2 - 1)) - B) / A) =
      (√(B ^ 2 + A * (a ^ 2 - 1)) ^ 2 - B ^ 2) / A := by
    field_simp
    ring
  rw [e, hs, div_eq_iff hA.ne']
  ring

lemma alg (a ε S Ch : ℝ) (ha : 1 < a) (hε : 0 < ε) (hS : ε ≤ S)
    (hCh2 : Ch ^ 2 = S ^ 2 + 1) (hSC : S < Ch) (hC2 : Ch < 2) :
    ∃ α, 0 < α ∧ (Ch + α * (ε ^ 3 * (12 + ε ^ 2))) ^ 2 = a ^ 2 + (S + α * (6 * ε ^ 4)) ^ 2 ∧
      S + α * (6 * ε ^ 4) < a * S := by
  obtain ⟨E0, hE0⟩ : ∃ E0 : ℝ, E0 = 6 * ε ^ 4 := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1 : ℝ, E1 = ε ^ 3 * (12 + ε ^ 2) := ⟨_, rfl⟩
  rw [← hE0, ← hE1]
  have hSpos : 0 < S := lt_of_lt_of_le hε hS
  have hChpos : 0 < Ch := lt_trans hSpos hSC
  have hE0pos : 0 < E0 := by rw [hE0]; positivity
  have hE01 : E0 < E1 := by
    have h1 : E1 - E0 = ε ^ 3 * (12 + ε ^ 2 - 6 * ε) := by rw [hE0, hE1]; ring
    have h2 : 0 < ε ^ 3 * (12 + ε ^ 2 - 6 * ε) := mul_pos (pow_pos hε 3) (by nlinarith)
    linarith
  have hE1pos : 0 < E1 := lt_trans hE0pos hE01
  have hA : 0 < E1 ^ 2 - E0 ^ 2 := by nlinarith
  have hB : 0 < E1 * Ch - E0 * S := by
    have := mul_lt_mul hE01 hSC.le hSpos hE1pos.le
    linarith
  have hW : 0 < E1 * S - E0 * Ch := by
    have h1 : 6 * ε * Ch < 12 * ε := by nlinarith
    have h2 : 12 * ε ≤ (12 + ε ^ 2) * S := by nlinarith [sq_nonneg ε]
    have h3 : E1 * S - E0 * Ch = ε ^ 3 * ((12 + ε ^ 2) * S - 6 * ε * Ch) := by
      rw [hE0, hE1]; ring
    rw [h3]
    exact mul_pos (pow_pos hε 3) (by linarith)
  obtain ⟨α, hα, hq⟩ := exists_alpha _ _ a hA hB ha
  have hY2 : (Ch + α * E1) ^ 2 = a ^ 2 + (S + α * E0) ^ 2 := by
    linear_combination hCh2 + hq
  refine ⟨α, hα, hY2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hXpos : 0 < S + α * E0 := by positivity
  have hYpos : 0 < Ch + α * E1 := by positivity
  have hlt : (S + α * E0) * Ch < (Ch + α * E1) * S := by nlinarith
  have hsq : ((S + α * E0) * Ch) ^ 2 < ((Ch + α * E1) * S) ^ 2 := by
    have := mul_pos (sub_pos.2 hlt)
      (add_pos (mul_pos hYpos hSpos) (mul_pos hXpos hChpos))
    nlinarith
  have e1 : ((Ch + α * E1) * S) ^ 2 = (a ^ 2 + (S + α * E0) ^ 2) * S ^ 2 := by
    rw [mul_pow, hY2]
  have e2 : ((S + α * E0) * Ch) ^ 2 = (S + α * E0) ^ 2 * S ^ 2 + (S + α * E0) ^ 2 := by
    rw [mul_pow, hCh2]; ring
  have h5 : (a * S) * (a * S) ≤ (S + α * E0) * (S + α * E0) :=
    mul_self_le_mul_self (by positivity) hcon
  rw [e1, e2] at hsq
  nlinarith

lemma cosh_lt_two (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : cosh ε < 2 := by
  have h1 : cosh ε ≤ cosh 1 := by
    rw [Real.cosh_le_cosh, abs_of_pos hε, abs_of_pos one_pos]
    exact hε1
  have h2 : cosh 1 = (exp 1 + exp (-1)) / 2 := Real.cosh_eq 1
  have h3 : exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have h4 := Real.exp_one_lt_d9
  have h5 : (2.7182818286 : ℝ) < 3 := by norm_num
  linarith

lemma data (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ α c, 0 < α ∧ 0 < c ∧ c < ε ∧ a * sinh (ε - c) = sinh ε + α * (6 * ε ^ 4) ∧
      a * cosh (ε - c) = cosh ε + α * (ε ^ 3 * (12 + ε ^ 2)) := by
  have ha0 : 0 < a := by linarith
  have hSpos : 0 < sinh ε := Real.sinh_pos_iff.2 hε
  obtain ⟨α, hα, hY2, hlt⟩ := alg a ε (sinh ε) (cosh ε) ha hε
    (Real.self_le_sinh_iff.2 hε.le) (Real.cosh_sq ε) (Real.sinh_lt_cosh ε) (cosh_lt_two ε hε hε1)
  have hXpos : 0 < sinh ε + α * (6 * ε ^ 4) := by positivity
  have hYpos : 0 < cosh ε + α * (ε ^ 3 * (12 + ε ^ 2)) := by
    have := Real.cosh_pos ε
    positivity
  refine ⟨α, ε - arsinh ((sinh ε + α * (6 * ε ^ 4)) / a), hα, ?_, ?_, ?_, ?_⟩
  · have : arsinh ((sinh ε + α * (6 * ε ^ 4)) / a) < ε := by
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, div_lt_iff₀ ha0]
      linarith
    linarith
  · have : 0 < arsinh ((sinh ε + α * (6 * ε ^ 4)) / a) :=
      Real.arsinh_pos_iff.2 (div_pos hXpos ha0)
    linarith
  · rw [sub_sub_cancel, Real.sinh_arsinh]
    field_simp
  · rw [sub_sub_cancel, Real.cosh_arsinh]
    have e : 1 + ((sinh ε + α * (6 * ε ^ 4)) / a) ^ 2 =
        ((cosh ε + α * (ε ^ 3 * (12 + ε ^ 2))) / a) ^ 2 := by
      rw [div_pow, div_pow, hY2]
      field_simp
    rw [e, Real.sqrt_sq (div_pos hYpos ha0).le]
    field_simp

lemma glue (G G' : ℝ → ℝ) (ε : ℝ) (hG : ∀ r, HasDerivAt G (G' r) r) (h0 : G ε = 0)
    (h1 : G' ε = 0) (r : ℝ) :
    HasDerivAt (fun x => if x ≤ ε then 0 else G x) (if r ≤ ε then 0 else G' r) r := by
  rcases lt_trichotomy r ε with h | h | h
  · rw [if_pos h.le]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact if_pos (le_of_lt hx)
  · subst h
    rw [if_pos le_rfl, hasDerivAt_iff_isLittleO]
    have hG' := hasDerivAt_iff_isLittleO.1 (hG r)
    rw [h1, h0] at hG'
    refine Asymptotics.IsBigO.trans_isLittleO
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) hG'
    simp only [le_refl, if_true, smul_zero, sub_zero, one_mul]
    by_cases hx : x ≤ r
    · rw [if_pos hx, norm_zero]
      exact norm_nonneg _
    · rw [if_neg hx]
  · rw [if_neg (not_le.2 h)]
    refine (hG r).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact if_neg (not_le.2 hx)

lemma part1 (a ε : ℝ) (ha : 1 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (c : ℝ) (f f' f'' : ℝ → ℝ),
      0 < c ∧ c < ε ∧
      (∀ r : ℝ, HasDerivAt f (f' r) r) ∧
      (∀ r : ℝ, HasDerivAt f' (f'' r) r) ∧
      Continuous f'' ∧
      f 0 = 0 ∧ f' 0 = 1 ∧
      (∀ r : ℝ, ε ≤ r → f r = a * Real.sinh (r - c)) ∧
      (∀ r : ℝ, 0 < r → 0 < f r ∧ -f'' r / f r ≤ -1) := by
  obtain ⟨α, c, hα, hc0, hcε, hX, hY⟩ := data a ε ha hε hε1
  have ha0 : 0 < a := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ε * (12 - ε ^ 2) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 6 - ε ^ 2 := ⟨_, rfl⟩
  have hLpos : 0 < L := by rw [hL]; nlinarith
  have hKpos : 0 < K := by rw [hK]; exact mul_pos hε (by nlinarith)
  have hP0 : ∀ r, HasDerivAt (fun x => sinh x + α * (K * x ^ 3 - L * x ^ 4))
      (cosh r + α * (3 * K * r ^ 2 - 4 * L * r ^ 3)) r := by
    intro r
    have := (Real.hasDerivAt_sinh r).add
      ((((hasDerivAt_pow 3 r).const_mul K).sub ((hasDerivAt_pow 4 r).const_mul L)).const_mul α)
    exact this.congr_deriv (by push_cast; ring)
  have hP1 : ∀ r, HasDerivAt (fun x => cosh x + α * (3 * K * x ^ 2 - 4 * L * x ^ 3))
      (sinh r + α * (6 * K * r - 12 * L * r ^ 2)) r := by
    intro r
    have := (Real.hasDerivAt_cosh r).add
      ((((hasDerivAt_pow 2 r).const_mul (3 * K)).sub
        ((hasDerivAt_pow 3 r).const_mul (4 * L))).const_mul α)
    exact this.congr_deriv (by push_cast; ring)
  have hH0 : ∀ r, HasDerivAt (fun x => a * sinh (x - c)) (a * cosh (r - c)) r := by
    intro r
    have := (((hasDerivAt_id r).sub_const c).sinh).const_mul a
    exact this.congr_deriv (by simp)
  have hH1 : ∀ r, HasDerivAt (fun x => a * cosh (x - c)) (a * sinh (r - c)) r := by
    intro r
    have := (((hasDerivAt_id r).sub_const c).cosh).const_mul a
    exact this.congr_deriv (by simp)
  have z0 : a * sinh (ε - c) - (sinh ε + α * (K * ε ^ 3 - L * ε ^ 4)) = 0 := by
    rw [hX, hK, hL]; ring
  have z1 : a * cosh (ε - c) - (cosh ε + α * (3 * K * ε ^ 2 - 4 * L * ε ^ 3)) = 0 := by
    rw [hY, hK, hL]; ring
  have z2 : a * sinh (ε - c) - (sinh ε + α * (6 * K * ε - 12 * L * ε ^ 2)) = 0 := by
    rw [hX, hK, hL]; ring
  have hk0 := glue (fun x => a * sinh (x - c) - (sinh x + α * (K * x ^ 3 - L * x ^ 4)))
    (fun x => a * cosh (x - c) - (cosh x + α * (3 * K * x ^ 2 - 4 * L * x ^ 3))) ε
    (fun r => (hH0 r).sub (hP0 r)) z0 z1
  have hk1 := glue (fun x => a * cosh (x - c) - (cosh x + α * (3 * K * x ^ 2 - 4 * L * x ^ 3)))
    (fun x => a * sinh (x - c) - (sinh x + α * (6 * K * x - 12 * L * x ^ 2))) ε
    (fun r => (hH1 r).sub (hP1 r)) z1 z2
  refine ⟨c,
    fun x => (sinh x + α * (K * x ^ 3 - L * x ^ 4)) +
      (if x ≤ ε then 0 else a * sinh (x - c) - (sinh x + α * (K * x ^ 3 - L * x ^ 4))),
    fun x => (cosh x + α * (3 * K * x ^ 2 - 4 * L * x ^ 3)) +
      (if x ≤ ε then 0 else
        a * cosh (x - c) - (cosh x + α * (3 * K * x ^ 2 - 4 * L * x ^ 3))),
    fun x => (sinh x + α * (6 * K * x - 12 * L * x ^ 2)) +
      (if x ≤ ε then 0 else
        a * sinh (x - c) - (sinh x + α * (6 * K * x - 12 * L * x ^ 2))),
    hc0, hcε, fun r => (hP0 r).add (hk0 r), fun r => (hP1 r).add (hk1 r), ?_, ?_, ?_, ?_, ?_⟩
  · refine Continuous.add (by fun_prop) ?_
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
    intro x hx
    have hx' : x = ε := hx
    rw [hx']
    exact z2.symm
  · simp only [if_pos hε.le]
    simp
  · simp only [if_pos hε.le]
    simp
  · intro r hr
    rcases eq_or_lt_of_le hr with h | h
    · rw [← h]
      simp only [le_refl, if_true]
      linarith
    · simp only [if_neg (not_le.2 h)]
      ring
  · intro r hr
    by_cases h : r ≤ ε
    · simp only [if_pos h, add_zero]
      have hsr : 0 < sinh r := Real.sinh_pos_iff.2 hr
      have hpoly : 0 ≤ K * r ^ 3 - L * r ^ 4 := by
        have e : K * r ^ 3 - L * r ^ 4 = r ^ 3 * (6 * ε + L * (ε - r)) := by
          rw [hK, hL]; ring
        rw [e]
        exact mul_nonneg (pow_pos hr 3).le
          (add_nonneg (by positivity) (mul_nonneg hLpos.le (sub_nonneg.2 h)))
      have hfpos : 0 < sinh r + α * (K * r ^ 3 - L * r ^ 4) :=
        add_pos_of_pos_of_nonneg hsr (mul_nonneg hα.le hpoly)
      refine ⟨hfpos, ?_⟩
      rw [neg_div, neg_le_neg_iff, le_div_iff₀ hfpos, one_mul]
      have e : (sinh r + α * (6 * K * r - 12 * L * r ^ 2)) -
          (sinh r + α * (K * r ^ 3 - L * r ^ 4)) =
          α * (r * ((ε - r) * (12 * L + K * (r + ε) - L * (r ^ 2 + r * ε + ε ^ 2)))) := by
        rw [hK, hL]; ring
      have hbr : 0 ≤ 12 * L + K * (r + ε) - L * (r ^ 2 + r * ε + ε ^ 2) := by
        have h1 : r ^ 2 + r * ε + ε ^ 2 ≤ 3 := by nlinarith
        have h2 : 0 ≤ K * (r + ε) := mul_nonneg hKpos.le (by linarith)
        nlinarith
      have hnn : 0 ≤ α * (r * ((ε - r) *
          (12 * L + K * (r + ε) - L * (r ^ 2 + r * ε + ε ^ 2)))) :=
        mul_nonneg hα.le (mul_nonneg hr.le (mul_nonneg (sub_nonneg.2 h) hbr))
      linarith
    · simp only [if_neg h]
      have hrc : 0 < r - c := by linarith [not_le.1 h]
      have hs : 0 < a * sinh (r - c) := mul_pos ha0 (Real.sinh_pos_iff.2 hrc)
      have e1 : sinh r + α * (K * r ^ 3 - L * r ^ 4) +
          (a * sinh (r - c) - (sinh r + α * (K * r ^ 3 - L * r ^ 4))) = a * sinh (r - c) := by
        ring
      have e2 : sinh r + α * (6 * K * r - 12 * L * r ^ 2) +
          (a * sinh (r - c) - (sinh r + α * (6 * K * r - 12 * L * r ^ 2))) =
          a * sinh (r - c) := by ring
      rw [e1, e2]
      refine ⟨hs, ?_⟩
      rw [neg_div, div_self hs.ne']

end OMA.P_mo_296200

/-- Part 1: glue sinh r + α(K r³ − L r⁴) on (−∞, ε] to a·sinh(r − c) on [ε, ∞) with K = ε(12 − ε²), L = 6 − ε², where α > 0 solves a quadratic and c = ε − arsinh(·), matching to second order at ε; f'' − f = α r (ε − r)(…) ≥ 0. Part 2: the Wronskian f' sinh − f cosh is monotone with equal endpoint values, so f'' = f on (0, ε), and then f' sinh(ε − r) + f cosh(ε − r) is constant, forcing a = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_296200.main :=
  ⟨fun a ε ha hε hε1 => OMA.P_mo_296200.part1 a ε ha hε hε1,
   fun a ε ha hε f f' f'' hf hf' f0 f'0 hcone =>
     OMA.P_mo_296200.part2 a ε ha hε f f' f'' hf hf' f0 f'0 hcone⟩
