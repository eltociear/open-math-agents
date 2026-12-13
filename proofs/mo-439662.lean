import OMAStatements.S_mo_439662
import Mathlib

namespace OMA.P_mo_439662

open OMA.S_mo_439662

lemma drift_zero : drift 0 = 0 := by simp [drift]

lemma drift_neg (x : ℝ) : drift (-x) = -drift x := by
  unfold drift
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : 0 < -x := by linarith
    have h2 : ¬ (0 < x) := by linarith
    simp [h1, h2, h]
  · subst h; simp
  · have h1 : ¬ (0 < -x) := by linarith
    have h2 : -x < 0 := by linarith
    simp [h1, h2, h]

lemma pos_deriv (c t : ℝ) : HasDerivAt (peanoPos c) (drift (peanoPos c t)) t := by
  rcases lt_trichotomy t c with h | h | h
  · have hv : peanoPos c t = 0 := by simp [peanoPos, h.le]
    rw [hv, drift_zero]
    have : peanoPos c =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [peanoPos, (Set.mem_Iio.1 hs).le]
    exact (hasDerivAt_const t 0).congr_of_eventuallyEq this
  · subst h
    have hv : peanoPos t t = 0 := by simp [peanoPos]
    rw [hv, drift_zero]
    have hl : HasDerivWithinAt (peanoPos t) 0 (Set.Iic t) t := by
      refine (hasDerivWithinAt_const t (Set.Iic t) (0:ℝ)).congr ?_ ?_
      · intro s hs; simp [peanoPos, Set.mem_Iic.1 hs]
      · simp [peanoPos]
    have hr : HasDerivWithinAt (peanoPos t) 0 (Set.Ici t) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s - t)^2) (2 * (t - t)^(2-1) * 1) t :=
        ((hasDerivAt_id' t).sub_const t).pow 2
      have h0' : HasDerivAt (fun s : ℝ => (s - t)^2) 0 t := by simpa using h0
      refine h0'.hasDerivWithinAt.congr ?_ ?_
      · intro s hs
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hs) with e | e
        · subst e; simp [peanoPos]
        · simp [peanoPos, not_le.2 e]
      · simp [peanoPos]
    have hu := hl.union hr
    rw [Set.Iic_union_Ici] at hu
    exact hasDerivWithinAt_univ.1 hu
  · have hv : peanoPos c t = (t - c)^2 := by simp [peanoPos, not_le.2 h]
    have hp : 0 < (t-c)^2 := by
      have : 0 < t - c := by linarith
      positivity
    rw [hv]
    have hd : drift ((t-c)^2) = 2 * (t - c) := by
      simp only [drift, if_pos hp]
      rw [Real.sqrt_sq (by linarith)]
    rw [hd]
    have h0 : HasDerivAt (fun s : ℝ => (s - c)^2) (2 * (t - c)) t := by
      have h00 : HasDerivAt (fun s : ℝ => (s - c)^2) (2 * (t - c)^(2-1) * 1) t :=
        ((hasDerivAt_id' t).sub_const c).pow 2
      simpa using h00
    have : peanoPos c =ᶠ[nhds t] fun s => (s - c)^2 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [peanoPos, not_le.2 (Set.mem_Ioi.1 hs)]
    exact h0.congr_of_eventuallyEq this

lemma neg_deriv (c t : ℝ) : HasDerivAt (peanoNeg c) (drift (peanoNeg c t)) t := by
  have : HasDerivAt (fun s => -peanoPos c s) (-drift (peanoPos c t)) t := (pos_deriv c t).neg
  show HasDerivAt (fun s => -peanoPos c s) (drift (-peanoPos c t)) t
  rw [drift_neg]; exact this

lemma pos_ne (c₁ c₂ : ℝ) (h : c₁ < c₂) : peanoPos c₁ ≠ peanoPos c₂ := by
  intro heq
  have e := congrFun heq c₂
  simp only [peanoPos, not_le.2 h, if_false, le_refl, if_true] at e
  have : 0 < (c₂ - c₁)^2 := by
    have : 0 < c₂ - c₁ := by linarith
    positivity
  linarith

end OMA.P_mo_439662

open OMA.S_mo_439662 OMA.P_mo_439662 in
/-- Piecewise differentiation (one-sided derivatives glued at t = c), oddness of the drift, and evaluation at suitable times to separate the branches. -/
theorem OMA.solution : type_of% @OMA.S_mo_439662.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    rw [drift_zero]; exact hasDerivAt_const t 0
  · intro c hc
    exact ⟨by simp [peanoPos, hc], by simp [peanoNeg, peanoPos, hc], pos_deriv c, neg_deriv c⟩
  · intro c₁ c₂ _ _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact pos_ne c₁ c₂ h
    · exact (pos_ne c₂ c₁ h).symm
  · intro c₁ c₂ _ _ heq
    have e := congrFun heq (c₁+1)
    have e1 : peanoPos c₁ (c₁+1) = 1 := by simp [peanoPos]
    have e2 : 0 ≤ peanoPos c₂ (c₁+1) := by
      unfold peanoPos; split_ifs
      exacts [le_rfl, sq_nonneg _]
    have e3 : peanoNeg c₂ (c₁+1) = -peanoPos c₂ (c₁+1) := rfl
    linarith
