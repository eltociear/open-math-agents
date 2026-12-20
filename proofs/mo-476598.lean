import OMAStatements.S_mo_476598
namespace OMA.P_mo_476598
open FormalMultilinearSeries OMA.S_mo_476598

theorem hser (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    HasFPowerSeriesOnBall (ofScalars ℂ c).sum (ofScalars ℂ c) 0 1 := by
  have hr : ((1 : NNReal) : ENNReal) ≤ (ofScalars ℂ c).radius :=
    (ofScalars ℂ c).le_radius_of_bound 1 (fun n => by
      rw [ofScalars_norm]; simpa using hc n)
  simp only [ENNReal.coe_one] at hr
  exact ((ofScalars ℂ c).hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hr)).mono one_pos hr

theorem val {f : ℂ → ℂ} {c : ℕ → ℂ} (h : HasFPowerSeriesOnBall f (ofScalars ℂ c) 0 1)
    (z : ℂ) (hz : ‖z‖ < 1) : f z = ∑' n, c n * z ^ n := by
  have hm : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr hz
  have := h.sum hm
  rw [zero_add] at this
  rw [this]
  exact ofScalars_sum_eq c z

end OMA.P_mo_476598

open FormalMultilinearSeries OMA.P_mo_476598 in
/-- Power series uniqueness forces a step-invariant coefficient sequence; the indicator of reaching 0 is step-invariant, so the converse follows by comparing with the geometric series. -/
theorem OMA.solution : type_of% @OMA.S_mo_476598.main := by
  constructor
  · intro H g hg x y hx hy
    obtain ⟨a, h1, h2⟩ := hg y hy
    have heq : ofScalars ℂ a = ofScalars ℂ (fun n => a (OMA.S_mo_476598.step n)) :=
      h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
    have ha : ∀ n, a (OMA.S_mo_476598.step n) = a n := fun n =>
      (congrFun (ofScalars_series_injective ℂ ℂ heq) n).symm
    have hk : ∀ k n, a (OMA.S_mo_476598.step^[k] n) = a n := by
      intro k
      induction k with
      | zero => intro n; rfl
      | succ k ih => intro n; rw [Function.iterate_succ_apply', ha, ih]
    have hall : ∀ n, a n = a 0 := fun n => by
      obtain ⟨k, hk'⟩ := H n
      rw [← hk k n, hk']
    have hv : ∀ z : ℂ, ‖z‖ < 1 → g z y = a 0 * (1 - z)⁻¹ := by
      intro z hz
      rw [val h1 z hz]
      simp_rw [hall]
      rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hz]
    rw [hv x hx, hv 0 (by simp)]
    simp [div_eq_mul_inv]
  · intro H
    by_contra hne
    push Not at hne
    obtain ⟨n0, hn0⟩ := hne
    classical
    have hiff : ∀ n, (∃ k, OMA.S_mo_476598.step^[k] (OMA.S_mo_476598.step n) = 0) ↔
        ∃ k, OMA.S_mo_476598.step^[k] n = 0 := by
      intro n
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          refine ⟨0, ?_⟩
          simp only [Function.iterate_zero_apply] at hk ⊢
          subst hk
          decide
        | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩
    let a : ℕ → ℂ := fun n => if ∃ k, OMA.S_mo_476598.step^[k] n = 0 then 1 else 0
    have ha : (fun n => a (OMA.S_mo_476598.step n)) = a := funext fun n => by
      simp only [a, hiff]
    have hab : ∀ n, ‖a n‖ ≤ 1 := fun n => by
      simp only [a]; split_ifs <;> simp
    have hst : ∀ c : ℕ → ℂ, (fun n => c (OMA.S_mo_476598.step n)) = c → (∀ n, ‖c n‖ ≤ 1) →
        OMA.S_mo_476598.Stationary (fun x _ => (ofScalars ℂ c).sum x) := by
      intro c hc hb y _
      refine ⟨c, hser c hb, ?_⟩
      rw [hc]
      exact hser c hb
    have h0 : ∀ c : ℕ → ℂ, (ofScalars ℂ c).sum 0 = c 0 := by
      intro c
      have := ofScalarsSum_zero (E := ℂ) c
      simpa [ofScalarsSum] using this
    have a0 : a 0 = 1 := by simp only [a]; rw [if_pos ⟨0, rfl⟩]
    have hE : Set.EqOn (ofScalars ℂ (fun _ => (1 : ℂ))).sum (ofScalars ℂ a).sum
        (Metric.eball (0 : ℂ) 1) := by
      intro x hx
      have hx' : ‖x‖ < 1 := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right] at hx
        exact ENNReal.ofReal_lt_one.mp hx
      have e1 := H _ (hst a ha hab) x 0 hx' (by simp)
      have e2 := H _ (hst (fun _ => 1) rfl (by simp)) x 0 hx' (by simp)
      rw [e1, e2, h0, h0, a0]
    have heq := (hser a hab).hasFPowerSeriesAt.eq_formalMultilinearSeries
      ((hser (fun _ => (1 : ℂ)) (by simp)).congr hE).hasFPowerSeriesAt
    have := congrFun (ofScalars_series_injective ℂ ℂ heq) n0
    simp only [a] at this
    rw [if_neg (by push Not; exact hn0)] at this
    exact zero_ne_one this
