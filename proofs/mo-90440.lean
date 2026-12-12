import OMAStatements.S_mo_90440
import Mathlib

namespace OMA.S_mo_90440.Pf
open Filter Topology

lemma hasDerivAt_g (q : ℝ) (hq : 0 ≤ q) (t : ℝ) :
    HasDerivAt (fun u : ℝ => |u| ^ q * u) ((q + 1) * |t| ^ q) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h1 : HasDerivAt (fun u : ℝ => -u) (-1) t := hasDerivAt_neg t
    have h2 := ((Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl (by linarith : -t ≠ 0))).comp t
      h1).neg
    have e : (fun u : ℝ => |u| ^ q * u) =ᶠ[𝓝 t] fun u => -((fun x => x ^ (q + 1)) ∘ (fun u => -u)) u := by
      filter_upwards [eventually_lt_nhds ht] with u hu
      simp only [Function.comp_apply]
      rw [abs_of_neg hu, Real.rpow_add_one (by linarith)]
      ring
    refine (h2.congr_of_eventuallyEq e).congr_deriv ?_
    rw [abs_of_neg ht]; simp
  · rcases eq_or_lt_of_le hq with rfl | hq'
    · simp only [Real.rpow_zero, one_mul, zero_add]
      exact hasDerivAt_id 0
    · rw [abs_zero, Real.zero_rpow hq'.ne', mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      have hc : Tendsto (fun u : ℝ => |u| ^ q) (𝓝[≠] 0) (𝓝 0) := by
        have := ((continuous_abs.rpow_const (fun _ => Or.inr hq)).tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa [Real.zero_rpow hq'.ne'] using this
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : u ≠ 0 := hu
      rw [slope_def_field]
      simp [hu0]
  · have h2 := Real.hasDerivAt_rpow_const (p := q + 1) (Or.inl ht.ne')
    have e : (fun u : ℝ => |u| ^ q * u) =ᶠ[𝓝 t] fun u => u ^ (q + 1) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      rw [abs_of_pos hu, Real.rpow_add_one hu.ne']
    refine (h2.congr_of_eventuallyEq e).congr_deriv ?_
    rw [abs_of_pos ht]; simp

lemma part1a (p : ℝ) (hp : 2 ≤ p) : ContDiff ℝ 2 (fun t : ℝ => |t| ^ p) := by
  have hp1 : 1 < p := by linarith
  have hf' : ∀ t : ℝ, HasDerivAt (fun t : ℝ => |t| ^ p) (p * (|t| ^ (p - 2) * t)) t := by
    intro t
    have := hasDerivAt_abs_rpow t hp1
    rwa [mul_assoc] at this
  have hderiv : deriv (fun t : ℝ => |t| ^ p) = fun t => p * (|t| ^ (p - 2) * t) :=
    funext fun t => (hf' t).deriv
  have hq : 0 ≤ p - 2 := by linarith
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hf' t).differentiableAt, fun h => by simp at h, ?_⟩
  rw [hderiv]
  apply contDiff_const.mul
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_g _ hq t).differentiableAt, ?_⟩
  rw [funext fun t => (hasDerivAt_g _ hq t).deriv]
  exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq))

variable {n : ℕ}

lemma hdExp (r : ℝ) (b v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun t => Real.cos (r * t) • b + (Real.sin (r * t) / r) • v)
      ((-(Real.sin (r * t) * r)) • b + ((Real.cos (r * t) * r) / r) • v) t := by
  have h1 : HasDerivAt (fun t => r * t) r t := by simpa using (hasDerivAt_id t).const_mul r
  have h2 := (Real.hasDerivAt_cos (r * t)).comp t h1
  have h3 := ((Real.hasDerivAt_sin (r * t)).comp t h1).div_const r
  have := (h2.smul_const b).add (h3.smul_const v)
  exact this.congr_deriv (by simp)

lemma hdExp2 (r : ℝ) (b v : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun t => (-(Real.sin (r * t) * r)) • b + ((Real.cos (r * t) * r) / r) • v)
      ((-(Real.cos (r * t) * r * r)) • b + ((-(Real.sin (r * t) * r) * r) / r) • v) t := by
  have h1 : HasDerivAt (fun t => r * t) r t := by simpa using (hasDerivAt_id t).const_mul r
  have h2 := (((Real.hasDerivAt_sin (r * t)).comp t h1).mul_const r).neg
  have h3 := (((Real.hasDerivAt_cos (r * t)).comp t h1).mul_const r).div_const r
  have := (h2.smul_const b).add (h3.smul_const v)
  exact this.congr_deriv (by simp)

end OMA.S_mo_90440.Pf

open OMA.S_mo_90440.Pf in
/-- Part 1 via `hasDerivAt_abs_rpow` and an explicit derivative of `|t|^q t`; part 2 by
differentiating `cos(rt) b + (sin(rt)/r) v`; part 3 with `θ = arccos ⟨a,b⟩` and
`v = -(θ/‖w‖) w`, `w = a - ⟨a,b⟩ b`. -/
theorem OMA.solution : type_of% @OMA.S_mo_90440.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp1 : 1 < p := by linarith
    refine ⟨part1a p hp, fun n x hx => ⟨?_, ?_⟩⟩
    · apply HasFDerivAt.fun_sum
      intro i _
      exact (hasDerivAt_abs_rpow (x i) hp1).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    · have : ∀ i, (p * |x i| ^ (p - 2) * x i) * x i = p * |x i| ^ p := by
        intro i
        rcases eq_or_ne (x i) 0 with h | h
        · rw [h]; simp [Real.zero_rpow (by linarith : p ≠ 0)]
        · have ha : 0 < |x i| := abs_pos.mpr h
          have e : x i * x i = |x i| ^ (2 : ℝ) := by
            rw [Real.rpow_two, sq_abs]; ring
          rw [mul_assoc, e, mul_assoc, ← Real.rpow_add ha]
          ring_nf
      rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum, hx, mul_one]
  · intro n b v hb hbv
    intro expMap
    by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      have he : expMap v = fun _ => b := by funext t; simp [expMap, hv]
      refine ⟨fun t => by rw [he]; exact hb, by rw [he], ?_, ?_⟩
      · rw [he, hv0]; exact hasDerivAt_const 0 b
      · intro t
        rw [he, hv]
        have : deriv (fun _ : ℝ => b) = fun _ => 0 := by funext s; simp
        rw [this]; simp
        exact hasDerivAt_const t 0
    · set r := ‖v‖ with hr
      have he : expMap v = fun t => Real.cos (r * t) • b + (Real.sin (r * t) / r) • v := by
        funext t
        show (if ‖v‖ = 0 then b else _) = _
        rw [if_neg (by rw [← hr]; exact hv), ← hr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro t
        rw [he]
        have hsq : ‖Real.cos (r * t) • b + (Real.sin (r * t) / r) • v‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hbv,
            hb, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, ← hr, abs_of_nonneg (norm_nonneg v)]
          simp only [mul_zero, mul_one]
          rw [mul_pow, div_pow, sq_abs, sq_abs, ← hr]
          field_simp
          linarith [Real.sin_sq_add_cos_sq (r * t)]
        have hn := norm_nonneg (Real.cos (r * t) • b + (Real.sin (r * t) / r) • v)
        nlinarith
      · rw [he]; simp
      · rw [he]
        have := hdExp r b v 0
        convert this using 1
        simp only [mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, neg_zero, zero_smul,
          one_mul, zero_add]
        rw [div_self hv, one_smul]
      · intro t
        have hD : deriv (expMap v) = fun s =>
            (-(Real.sin (r * s) * r)) • b + ((Real.cos (r * s) * r) / r) • v := by
          rw [he]; funext s; exact (hdExp r b v s).deriv
        rw [hD, he]
        have := hdExp2 r b v t
        convert this using 1
        rw [smul_add, smul_smul, smul_smul]
        congr 2
        · ring
        · field_simp
  · intro n a b ha hb hab
    set c := inner ℝ a b with hc
    set w := a - c • b with hw
    have hbb : inner ℝ b b = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
    have hba : inner ℝ b a = c := by rw [real_inner_comm]
    have hbw : inner ℝ b w = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, hba, hbb]; ring
    have hw2 : ‖w‖ ^ 2 = 1 - c ^ 2 := by
      rw [hw, norm_sub_sq_real, norm_smul, inner_smul_right, ha, hb, Real.norm_eq_abs, ← hc]
      rw [mul_pow, sq_abs]; ring
    have hc1 : c ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    have key2 : ∀ x : EuclideanSpace ℝ (Fin n), x = (2 * c) • b - a →
        ‖x‖ = 1 ∧ inner ℝ x b = c := by
      intro x hx
      subst hx
      have hi : inner ℝ ((2 * c) • b - a) b = c := by
        rw [inner_sub_left, inner_smul_left, hbb, ← hc]; simp; ring
      refine ⟨?_, hi⟩
      have hsq : ‖(2 * c) • b - a‖ ^ 2 = 1 := by
        rw [norm_sub_sq_real, norm_smul, inner_smul_left, ha, hb, hba, Real.norm_eq_abs]
        simp; rw [mul_pow, sq_abs]; ring
      have hn := norm_nonneg ((2 * c) • b - a)
      nlinarith
    by_cases hw0 : ‖w‖ = 0
    · have hwz : w = 0 := norm_eq_zero.mp hw0
      have hcc : c = 1 := by
        have : c ^ 2 = 1 := by nlinarith
        have h2 : (c - 1) * (c + 1) = 0 := by ring_nf; linarith
        rcases mul_eq_zero.mp h2 with h | h
        · linarith
        · linarith
      have hab' : a = b := by
        have : a = c • b := by rw [hw] at hwz; exact sub_eq_zero.mp hwz
        rw [this, hcc, one_smul]
      refine ⟨0, by simp, by simp [hab'], ?_⟩
      intro cc
      have hcc' : cc = (2 * c) • b - a := by
        simp only [cc, norm_zero, if_true]
        rw [hab', hcc]; module
      exact ⟨hcc', key2 cc hcc'⟩
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hclt : c < 1 := by
        by_contra h
        have : c = 1 := le_antisymm hc1 (not_lt.mp h)
        apply hw0
        have : ‖w‖ ^ 2 = 0 := by rw [hw2, this]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      set θ := Real.arccos c with hθ
      have hθpos : 0 < θ := Real.arccos_pos.mpr hclt
      have hcos : Real.cos θ = c := Real.cos_arccos (by linarith) hc1
      have hsin : Real.sin θ = ‖w‖ := by
        rw [hθ, Real.sin_arccos, ← hw2, Real.sqrt_sq (norm_nonneg w)]
      set v := (-(θ / ‖w‖)) • w with hv
      have hnv : ‖v‖ = θ := by
        rw [hv, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hθpos,
          abs_of_pos hwpos]
        field_simp
      have hnv' : ‖-v‖ = θ := by rw [norm_neg, hnv]
      refine ⟨v, ?_, ?_, ?_⟩
      · rw [hv, inner_smul_right, hbw, mul_zero]
      · rw [if_neg (by rw [hnv']; exact hθpos.ne'), hnv', hcos, hsin, hv, hw]
        rw [neg_smul, neg_neg, smul_smul]
        rw [show ‖w‖ / θ * (θ / ‖w‖) = 1 by field_simp]
        rw [one_smul]; abel
      · intro cc
        have hcc' : cc = (2 * c) • b - a := by
          simp only [cc]
          rw [if_neg (by rw [hnv]; exact hθpos.ne'), hnv, hcos, hsin, hv, smul_smul]
          rw [show ‖w‖ / θ * -(θ / ‖w‖) = -1 by field_simp]
          rw [hw]; module
        exact ⟨hcc', key2 cc hcc'⟩
