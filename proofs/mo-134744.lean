import OMAStatements.S_mo_134744
import Mathlib

namespace OMA.P_mo_134744
open OMA.S_mo_134744

theorem wss2 {K : Type*} [Field K] (w : Fin 2 → Kˣ) (x : Fin 2 → K) :
    QuadraticMap.weightedSumSquares K w x = (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) := by
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Units.smul_def]

theorem wss3 {K : Type*} [Field K] (w : Fin 3 → Kˣ) (x : Fin 3 → K) :
    QuadraticMap.weightedSumSquares K w x =
      (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + (w 2 : K) * (x 2 * x 2) := by
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Units.smul_def]

theorem wss4 {K : Type*} [Field K] (w : Fin 4 → Kˣ) (x : Fin 4 → K) :
    QuadraticMap.weightedSumSquares K w x =
      (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + (w 2 : K) * (x 2 * x 2)
        + (w 3 : K) * (x 3 * x 3) := by
  simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, Units.smul_def]

theorem ne2 {K : Type*} [Field K] (x : Fin 2 → K) : x ≠ 0 ↔ (x 0 ≠ 0 ∨ x 1 ≠ 0) := by
  constructor
  · intro h; by_contra h'; push_neg at h'; apply h; funext i; fin_cases i <;> simp [h'.1, h'.2]
  · rintro h e; subst e; simp at h

theorem ne3 {K : Type*} [Field K] (x : Fin 3 → K) : x ≠ 0 ↔ (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) := by
  constructor
  · intro h; by_contra h'; push_neg at h'; apply h; funext i
    fin_cases i <;> simp [h'.1, h'.2.1, h'.2.2]
  · rintro h e; subst e; simp at h

theorem ne4 {K : Type*} [Field K] (x : Fin 4 → K) :
    x ≠ 0 ↔ (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) := by
  constructor
  · intro h; by_contra h'; push_neg at h'; apply h; funext i
    fin_cases i <;> simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2]
  · rintro h e; subst e; simp at h

theorem iso_iff {K : Type*} [Field K] (w : Fin 4 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ∃ x : Fin 4 → K, (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0) ∧
        (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + (w 2 : K) * (x 2 * x 2)
          + (w 3 : K) * (x 3 * x 3) = 0 := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  simp only [ne4, wss4]

theorem iso_iff3 {K : Type*} [Field K] (w : Fin 3 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ∃ x : Fin 3 → K, (x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0) ∧
        (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) + (w 2 : K) * (x 2 * x 2) = 0 := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  simp only [ne3, wss3]

theorem iso_iff2 {K : Type*} [Field K] (w : Fin 2 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ∃ x : Fin 2 → K, (x 0 ≠ 0 ∨ x 1 ≠ 0) ∧
        (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) = 0 := by
  rw [QuadraticMap.not_anisotropic_iff_exists]
  simp only [ne2, wss2]

/-- explicit 4-vector -/
def v4 {K : Type*} (a b c d : K) : Fin 4 → K := ![a, b, c, d]
def v3 {K : Type*} (a b c : K) : Fin 3 → K := ![a, b, c]

theorem part3 {K : Type*} [Field K] (w : Fin 2 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ∃ c : K, c ^ 2 = -((w 0 : K) * (w 1 : K)) := by
  rw [iso_iff2]
  have h0 := (w 0).ne_zero
  have h1 := (w 1).ne_zero
  constructor
  · rintro ⟨x, hx, he⟩
    have hy : x 1 ≠ 0 := by
      intro hy; rw [hy] at he hx
      have : x 0 * x 0 = 0 := by simpa [h0] using he
      simp at this; simp [this] at hx
    refine ⟨(w 0 : K) * x 0 / x 1, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hy)]
    linear_combination (w 0 : K) * he
  · rintro ⟨c, hc⟩
    refine ⟨![c, (w 0 : K)], Or.inr (by simpa using h0), ?_⟩
    simp
    linear_combination (w 0 : K) * hc

theorem glue {K : Type*} [Field K] [DecidableEq K] (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K)
    (hx : x ≠ 0) (hxe : QuadraticMap.weightedSumSquares K (ternLeft w t) x = 0)
    (hy : y ≠ 0) (hye : QuadraticMap.weightedSumSquares K (ternRight w t) y = 0) :
    glueTernarySolutions x y ≠ 0 ∧
      QuadraticMap.weightedSumSquares K w (glueTernarySolutions x y) = 0 := by
  rw [wss3] at hxe hye
  rw [ne3] at hx hy
  simp only [ternLeft, ternRight, Units.val_neg] at hxe hye
  have ht := t.ne_zero
  rw [ne4, wss4]
  unfold glueTernarySolutions
  by_cases h2 : x 2 = 0
  · simp only [h2, if_true]
    rw [h2] at hxe hx
    refine ⟨by simpa using hx, ?_⟩
    simp; linear_combination hxe
  · by_cases h3 : y 2 = 0
    · simp only [h2, h3, if_true, if_false]
      rw [h3] at hye hy
      refine ⟨by simpa using hy, ?_⟩
      simp; linear_combination hye
    · simp only [h2, h3, if_false]
      refine ⟨?_, ?_⟩
      · by_contra hc
        push_neg at hc
        have a0 : x 0 = 0 := by simpa [h3] using hc.1
        have a1 : x 1 = 0 := by simpa [h3] using hc.2.1
        rw [a0, a1] at hxe
        have : (t : K) * (x 2 * x 2) = 0 := by linear_combination -hxe
        simp [ht, h2] at this
      · try dsimp only
        linear_combination (y 2 * y 2) * hxe + (x 2 * x 2) * hye

theorem part4 {K : Type*} [Field K] (w : Fin 4 → Kˣ) :
    ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares K (binLeft w)).Anisotropic ∨
      ¬ (QuadraticMap.weightedSumSquares K (binRight w)).Anisotropic ∨
      ∃ t : Kˣ,
        ¬ (QuadraticMap.weightedSumSquares K (ternLeft w t)).Anisotropic ∧
        ¬ (QuadraticMap.weightedSumSquares K (ternRight w t)).Anisotropic := by
  classical
  constructor
  · rw [iso_iff]
    rintro ⟨x, hx, he⟩
    by_cases hs : (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1) = 0
    · by_cases h01 : x 0 ≠ 0 ∨ x 1 ≠ 0
      · left; rw [iso_iff2]; exact ⟨![x 0, x 1], by simpa using h01, by simpa [binLeft] using hs⟩
      · right; left; rw [iso_iff2]
        push_neg at h01
        refine ⟨![x 2, x 3], ?_, ?_⟩
        · simp only [h01.1, h01.2, ne_eq, not_true_eq_false, false_or] at hx; simpa using hx
        · simp [binRight]; linear_combination he - hs
    · right; right
      refine ⟨Units.mk0 _ hs, ?_, ?_⟩
      · rw [iso_iff3]; refine ⟨![x 0, x 1, 1], by simp, ?_⟩
        simp [ternLeft]
      · rw [iso_iff3]; refine ⟨![x 2, x 3, 1], by simp, ?_⟩
        simp [ternRight]; linear_combination he
  · rintro (h | h | ⟨t, h1, h2⟩)
    · rw [iso_iff2] at h; rw [iso_iff]
      obtain ⟨x, hx, he⟩ := h
      refine ⟨![x 0, x 1, 0, 0], by simpa using hx, ?_⟩
      simp [binLeft] at he ⊢; linear_combination he
    · rw [iso_iff2] at h; rw [iso_iff]
      obtain ⟨x, hx, he⟩ := h
      refine ⟨![0, 0, x 0, x 1], by simpa using hx, ?_⟩
      simp [binRight] at he ⊢; linear_combination he
    · rw [QuadraticMap.not_anisotropic_iff_exists] at h1 h2
      obtain ⟨x, hx, hxe⟩ := h1
      obtain ⟨y, hy, hye⟩ := h2
      obtain ⟨g1, g2⟩ := glue w t x y hx hxe hy hye
      rw [QuadraticMap.not_anisotropic_iff_exists]
      exact ⟨_, g1, g2⟩

theorem part6 {K : Type*} [Field K] (w : Fin 4 → Kˣ) (c : Kˣ)
    (hc : (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) = (c : K) ^ 2) :
    (¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares K (ternDrop3 w)).Anisotropic) := by
  rw [iso_iff, iso_iff3]
  have h0 := (w 0).ne_zero
  have h1 := (w 1).ne_zero
  have h2 := (w 2).ne_zero
  have h3 := (w 3).ne_zero
  have hc0 := c.ne_zero
  simp only [ternDrop3]
  set a := (w 0 : K); set b := (w 1 : K); set cc := (w 2 : K); set d := (w 3 : K)
  constructor
  · rintro ⟨x, hx, he⟩
    by_cases hu : x 3 = 0
    · refine ⟨![x 0, x 1, x 2], ?_, ?_⟩
      · simp only [hu, ne_eq, not_true_eq_false, or_false] at hx; simpa using hx
      · simp; rw [hu] at he; linear_combination he
    · set W := (c : K) * x 3 / (a * b * cc) with hW
      have hWne : W ≠ 0 := by rw [hW]; simp [hc0, hu, h0, h1, h2]
      have habc : a * b * cc ≠ 0 := by simp [h0, h1, h2]
      have k : a * b * cc * W = c * x 3 := by rw [hW]; field_simp
      have hdW : a * b * cc * (W * W) = d * (x 3 * x 3) := by
        have : (a * b * cc * (W * W) - d * (x 3 * x 3)) * (a * b * cc) = 0 := by
          linear_combination (a * b * cc * W + c * x 3) * k - (x 3 * x 3) * hc
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h habc
      have he' : a * (x 0 * x 0) + b * (x 1 * x 1) + cc * (x 2 * x 2) + a * b * cc * (W * W) = 0 := by
        rw [hdW]; exact he
      by_cases hz : x 2 * x 2 + a * b * (W * W) = 0
      · refine ⟨![x 2, a * W, 0], by simp [h0, hWne], ?_⟩
        simp; linear_combination a * hz
      · refine ⟨![x 0 * x 2 - b * x 1 * W, x 1 * x 2 + a * x 0 * W, x 2 * x 2 + a * b * (W * W)],
          by simp [hz], ?_⟩
        simp
        linear_combination (x 2 * x 2 + a * b * (W * W)) * he'
  · rintro ⟨x, hx, he⟩
    refine ⟨![x 0, x 1, x 2, 0], by simpa using hx, ?_⟩
    simp; linear_combination he

end OMA.P_mo_134744

open OMA.P_mo_134744 in
/-- Diagonalize via Mathlib, explicit binary/ternary/quaternary witnesses, and a direct
square-discriminant reduction formula. -/
theorem OMA.solution : type_of% @OMA.S_mo_134744.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ _ Q hQ hA
    apply hQ
    intro x hx
    apply hA
    rw [← QuadraticMap.associated_eq_self_apply K Q x]
    exact hx x
  · intro K V _ _ _ _ _ Q h4 hQ
    obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q hQ
    revert w
    rw [h4]
    intro w e
    refine ⟨w, ⟨e⟩, ?_⟩
    rw [QuadraticMap.not_anisotropic_iff_exists, QuadraticMap.not_anisotropic_iff_exists]
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨e x, by simpa using hx, by rw [e.map_app]; exact he⟩
    · rintro ⟨x, hx, he⟩
      refine ⟨e.symm x, by simpa using hx, ?_⟩
      have hx' : e (e.symm x) = x := e.toLinearEquiv.apply_symm_apply x
      rw [← e.map_app, hx']; exact he
  · intro K _ w; exact part3 w
  · intro K _ w; exact part4 w
  · intro K _ _ w t x y hx hxe hy hye; exact glue w t x y hx hxe hy hye
  · intro K _ w c hc; exact part6 w c hc
  · intro K V _ _ _ Q v₀ hv
    refine ⟨fun u => ?_, fun u hu hp => ⟨-QuadraticMap.polar Q v₀ u, neg_ne_zero.mpr hp, ?_⟩⟩
    · unfold OMA.S_mo_134744.secantParam
      rw [sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q, QuadraticMap.map_smul,
        QuadraticMap.map_smul, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hv]
      simp only [smul_eq_mul]; ring
    · unfold OMA.S_mo_134744.secantParam; rw [hu]; simp [sub_eq_add_neg, neg_smul]
