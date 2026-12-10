import OMAStatements.S_mo_356092
import Mathlib

namespace OMA.Sol356092

open OMA.S_mo_356092

theorem part1 (ι : Type) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpos : 0 < ∑ i ∈ s, w i) (f : ι → ℝ) (B : ℝ) (hB : momentRatio s w f ≤ B) :
    ∃ i ∈ s, 0 < w i ∧ f i ≤ B ∧ ((∀ j ∈ s, 0 ≤ f j) → |f i| ≤ B) := by
  have h1 : ∑ i ∈ s, w i * f i ≤ B * ∑ i ∈ s, w i := (div_le_iff₀ hpos).mp hB
  by_contra hcon
  have hall : ∀ i ∈ s, 0 < w i → B < f i := by
    intro i hi hwi
    by_contra hle
    exact hcon ⟨i, hi, hwi, not_lt.mp hle, fun hnn => by
      rw [abs_of_nonneg (hnn i hi)]; exact not_lt.mp hle⟩
  obtain ⟨i0, hi0, hwi0⟩ : ∃ i ∈ s, 0 < w i := by
    by_contra hno
    have hz : ∑ i ∈ s, w i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h2 : ¬ 0 < w i := fun h => hno ⟨i, hi, h⟩
      exact le_antisymm (not_lt.mp h2) (hw i hi)
    rw [hz] at hpos
    exact lt_irrefl _ hpos
  have h2 : ∑ i ∈ s, w i * B < ∑ i ∈ s, w i * f i := by
    apply Finset.sum_lt_sum
    · intro i hi
      rcases (hw i hi).lt_or_eq with hlt | heq
      · exact mul_le_mul_of_nonneg_left (hall i hi hlt).le (hw i hi)
      · rw [← heq, zero_mul, zero_mul]
    · exact ⟨i0, hi0, mul_lt_mul_of_pos_left (hall i0 hi0 hwi0) hwi0⟩
  rw [← Finset.sum_mul, mul_comm] at h2
  exact lt_irrefl _ (lt_of_lt_of_le h2 h1)

theorem part2 (ι : Type) (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a : ι) (ha : a ∈ s) (b : ι) (hb : b ∈ s) (hab : a ≠ b) (hwa : 0 < w a) (hwb : 0 < w b)
    (K : ℝ) (hK : 0 < K) :
    ∃ f : ι → ℝ, momentRatio s w f = 0 ∧ ∀ i ∈ s, K < |f i| := by
  classical
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℝ, S0 = ∑ i ∈ (s.erase a).erase b, w i * (K + 1) := ⟨_, rfl⟩
  have hS0nn : 0 ≤ S0 := by
    rw [hS0]
    apply Finset.sum_nonneg
    intro i hi
    have his : i ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)
    exact mul_nonneg (hw i his) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = K + 1 + K * w b / w a := ⟨_, rfl⟩
  have hwaL : w a * L = w a * (K + 1) + K * w b := by
    rw [hL]; field_simp
  have hLK : K < L := by
    rw [hL]
    have : 0 ≤ K * w b / w a := by positivity
    linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -(S0 + w a * L) / w b := ⟨_, rfl⟩
  have hwby : w b * y = -(S0 + w a * L) := by
    rw [hy]; field_simp
  have hyK : K < |y| := by
    have hneg : y < 0 := by
      rw [hy]
      apply div_neg_of_neg_of_pos _ hwb
      nlinarith
    rw [abs_of_neg hneg]
    have h3 : K * w b < S0 + w a * L := by nlinarith
    have h4 : K * w b < w b * (-y) := by linarith
    nlinarith
  refine ⟨fun i => if i = a then L else if i = b then y else K + 1, ?_, ?_⟩
  · have hbs : b ∈ s.erase a := Finset.mem_erase.mpr ⟨fun h => hab h.symm, hb⟩
    have hsum : ∑ i ∈ s, w i * (if i = a then L else if i = b then y else K + 1) = 0 := by
      rw [← Finset.add_sum_erase s _ ha, ← Finset.add_sum_erase (s.erase a) _ hbs]
      rw [if_pos rfl, if_neg (fun h => hab h.symm), if_pos rfl]
      have hrest : ∑ i ∈ (s.erase a).erase b,
          w i * (if i = a then L else if i = b then y else K + 1) = S0 := by
        rw [hS0]
        apply Finset.sum_congr rfl
        intro i hi
        have hib : i ≠ b := Finset.ne_of_mem_erase hi
        have hia : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        rw [if_neg hia, if_neg hib]
      rw [hrest, hwby]
      ring
    unfold momentRatio
    rw [hsum, zero_div]
  · intro i _
    dsimp only
    by_cases hia : i = a
    · rw [if_pos hia, abs_of_pos (by linarith)]
      exact hLK
    · rw [if_neg hia]
      by_cases hib : i = b
      · rw [if_pos hib]
        exact hyK
      · rw [if_neg hib, abs_of_pos (by linarith)]
        linarith

end OMA.Sol356092

theorem OMA.solution : type_of% @OMA.S_mo_356092.main :=
  fun ι s w hw hpos => ⟨fun f B hB => OMA.Sol356092.part1 ι s w hw hpos f B hB,
    fun ⟨a, ha, b, hb, hab, hwa, hwb⟩ K hK =>
      OMA.Sol356092.part2 ι s w hw a ha b hb hab hwa hwb K hK⟩
