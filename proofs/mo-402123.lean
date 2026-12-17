import OMAStatements.S_mo_402123
import Mathlib

namespace OMA.P_mo_402123
open OMA.S_mo_402123

theorem altSum_eq (f : Nat → Nat) (m : Nat) :
    altSum f m = ∑ j ∈ Finset.range m, altTerm j (f j) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih => simp [altSum, Finset.sum_range_succ, ih]

theorem part1 (d n : Nat) (c b r : Nat → Nat) (h0 : r 0 = 0) (hd : r (d + 1) = 0)
    (hc : ∀ k, k ≤ d → c k = b k + r k + r (k + 1)) :
    (∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k)) ∧
      altSum c (d + 1) = altSum b (d + 1) ∧
      (∀ k, k ≤ d → b k ≤ c k) ∧
      ((∀ k, n < k → k ≤ d → c k = 0) →
        ∀ k, n < k → k ≤ d → b k = 0 ∧ r k = 0 ∧ r (k + 1) = 0) := by
  have h1 : ∀ k, k ≤ d + 1 → altSum c k - altSum b k = altTerm (k + 1) (r k) := by
    intro k
    induction k with
    | zero => intro _; simp [altSum, altTerm, h0]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have hck := hc k (by omega)
      simp only [altSum]
      unfold altTerm at *
      rw [hck] at *
      push_cast at *
      split_ifs at * <;> omega
  refine ⟨h1, ?_, ?_, ?_⟩
  · have := h1 (d + 1) le_rfl
    rw [hd] at this
    simp [altTerm] at this
    linarith
  · intro k hk; rw [hc k hk]; omega
  · intro h k hk1 hk2
    have := h k hk1 hk2
    rw [hc k hk2] at this
    omega

theorem part2 (n : Nat) (c : Nat → Nat) :
      (∀ k, k ≤ 2 * n → dualIndex (2 * n) (dualIndex (2 * n) k) = k) ∧
      (∀ k, k ≤ 2 * n → (k ≤ n ↔ n ≤ dualIndex (2 * n) k)) ∧
      ((∀ k, n < k → k ≤ 2 * n → c k = 0) →
        ∀ k, k < n → dualCounts (2 * n) c k = 0) ∧
      altSum (dualCounts (2 * n) c) (2 * n + 1) = altSum c (2 * n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk; simp [dualIndex]; omega
  · intro k hk; simp [dualIndex]; omega
  · intro h k hk
    simp only [dualCounts, dualIndex]
    rw [if_pos (by omega)]
    exact h _ (by omega) (by omega)
  · rw [altSum_eq, altSum_eq, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [dualCounts, dualIndex]
    rw [if_pos (by omega)]
    have e : 2 * n - (2 * n + 1 - 1 - j) = j := by omega
    rw [e]
    unfold altTerm
    have : (2 * n + 1 - 1 - j) % 2 = j % 2 := by omega
    rw [this]

theorem negCount_append (xs ys : List Int) :
    negCount (xs ++ ys) = negCount xs + negCount ys := by
  induction xs with
  | nil => simp [negCount]
  | cons x xs ih => simp [negCount, ih]; omega

theorem negCount_negHess (xs : List Int) : negCount (negHess xs) = posCount xs := by
  induction xs with
  | nil => simp [negCount, negHess, posCount]
  | cons x xs ih =>
    simp only [negHess, List.map_cons, negCount, posCount] at *
    rw [ih]
    congr 1
    by_cases h : 0 < x
    · simp [h]
    · simp [h]

theorem neg_pos (xs : List Int) (h : nonDegenerate xs) :
    negCount xs + posCount xs = xs.length := by
  induction xs with
  | nil => simp [negCount, posCount]
  | cons x xs ih =>
    have hx : x ≠ 0 := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [negCount, posCount, List.length_cons]
    split_ifs <;> omega

theorem quad_nonneg (w x : List Int) (hw : ∀ a, a ∈ w → 1 ≤ a) : 0 ≤ quadEnergy w x := by
  induction w generalizing x with
  | nil => simp [quadEnergy]
  | cons a w ih =>
    cases x with
    | nil => simp [quadEnergy]
    | cons z x =>
      simp only [quadEnergy]
      have ha := hw a (by simp)
      have := ih x (fun b hb => hw b (by simp [hb]))
      have : 0 ≤ a * (z * z) := mul_nonneg (by omega) (mul_self_nonneg z)
      omega

theorem quad_zero (w x : List Int) (hx : ∀ z, z ∈ x → z = 0) : quadEnergy w x = 0 := by
  induction w generalizing x with
  | nil => simp [quadEnergy]
  | cons a w ih =>
    cases x with
    | nil => simp [quadEnergy]
    | cons z x =>
      simp only [quadEnergy]
      rw [hx z (by simp), ih x (fun y hy => hx y (by simp [hy]))]
      simp

theorem quad_ge (w x : List Int) (R : Int) (hw : ∀ a, a ∈ w → 1 ≤ a)
    (hl : w.length = x.length) (hz : ∃ z, z ∈ x ∧ R ≤ z * z) : R ≤ quadEnergy w x := by
  induction w generalizing x with
  | nil =>
    cases x with
    | nil => simp at hz
    | cons _ _ => simp at hl
  | cons a w ih =>
    cases x with
    | nil => simp at hl
    | cons z x =>
      simp only [quadEnergy]
      have ha := hw a (by simp)
      have hw' : ∀ b, b ∈ w → 1 ≤ b := fun b hb => hw b (by simp [hb])
      have hnn := quad_nonneg w x hw'
      have hzz := mul_self_nonneg z
      have h2 : z * z ≤ a * (z * z) := by nlinarith
      obtain ⟨y, hy, hR⟩ := hz
      simp at hy
      rcases hy with rfl | hy
      · omega
      · have := ih x hw' (by simpa using hl) ⟨y, hy, hR⟩
        have : 0 ≤ a * (z * z) := by nlinarith
        omega

theorem part4 (d n k : Nat) (c : Nat → Nat) (hkd : k + 1 ≤ d) (h1 : 1 ≤ c k)
    (h2 : 1 ≤ c (k + 1)) :
      altSum (cancelPair c k) (d + 1) = altSum c (d + 1) ∧
      ((∀ j, n < j → j ≤ d → c j = 0) →
        ∀ j, n < j → j ≤ d → cancelPair c k j = 0) ∧
      (n < k → supercritCount (cancelPair c k) n (d + 1) + 2 = supercritCount c n (d + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ m, altSum (cancelPair c k) m = altSum c m
        - (if k < m then altTerm k 1 else 0) - (if k + 1 < m then altTerm (k + 1) 1 else 0) := by
      intro m
      induction m with
      | zero => simp [altSum]
      | succ m ih =>
        simp only [altSum]
        rw [ih]
        unfold altTerm cancelPair
        push_cast
        split_ifs at * <;> (try subst_vars) <;> omega
    rw [key]
    rw [if_pos (by omega), if_pos (by omega)]
    unfold altTerm
    split_ifs <;> omega
  · intro h j hj1 hj2
    have := h j hj1 hj2
    unfold cancelPair
    split_ifs <;> omega
  · intro hnk
    have key : ∀ m, supercritCount (cancelPair c k) n m + (if k < m then 1 else 0)
        + (if k + 1 < m then 1 else 0) = supercritCount c n m := by
      intro m
      induction m with
      | zero => simp [supercritCount]
      | succ m ih =>
        simp only [supercritCount]
        rw [← ih]
        unfold cancelPair
        split_ifs at * <;> (try subst_vars) <;> omega
    rw [← key, if_pos (by omega), if_pos (by omega)]

end OMA.P_mo_402123

open OMA.P_mo_402123 in
/-- Elementary inductions on alternating sums, list counts, and handle-pair bookkeeping. -/
theorem OMA.solution : type_of% @OMA.S_mo_402123.main := by
  refine ⟨fun d n c b r h0 hd hc => part1 d n c b r h0 hd hc, fun n c => part2 n c, ?_,
    fun d n k c hkd h1 h2 => part4 d n k c hkd h1 h2⟩
  refine ⟨negCount_append, negCount_negHess, ?_, ?_⟩
  · intro n xs hnd hl
    rw [negCount_negHess]
    have := neg_pos xs hnd
    omega
  · intro w x R hw
    exact ⟨quad_nonneg w x hw, quad_zero w x, quad_ge w x R hw⟩
