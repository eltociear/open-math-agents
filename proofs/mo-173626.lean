import OMAStatements.S_mo_173626
import Mathlib

namespace OMA.P_mo_173626
open OMA.S_mo_173626

lemma countEq_append (r : Nat) (l₁ l₂ : List (Nat × Nat)) :
    countEq r (l₁ ++ l₂) = countEq r l₁ + countEq r l₂ := by
  induction l₁ with
  | nil => simp [countEq]
  | cons x l ih => obtain ⟨a, b⟩ := x; simp [countEq, ih]; omega

lemma countGe_append (r : Nat) (l₁ l₂ : List (Nat × Nat)) :
    countGe r (l₁ ++ l₂) = countGe r l₁ + countGe r l₂ := by
  induction l₁ with
  | nil => simp [countGe]
  | cons x l ih => obtain ⟨a, b⟩ := x; simp [countGe, ih]; omega

lemma countParity_append (r : Nat) (l₁ l₂ : List (Nat × Nat)) :
    countParity r (l₁ ++ l₂) = countParity r l₁ + countParity r l₂ := by
  induction l₁ with
  | nil => simp [countParity]
  | cons x l ih => obtain ⟨a, b⟩ := x; simp [countParity, ih]; omega

lemma selmerMoment_append (p : Nat) (l₁ l₂ : List (Nat × Nat)) :
    selmerMoment p (l₁ ++ l₂) = selmerMoment p l₁ + selmerMoment p l₂ := by
  induction l₁ with
  | nil => simp [selmerMoment]
  | cons x l ih => obtain ⟨a, b⟩ := x; simp [selmerMoment, ih]; omega

lemma countEq_rep (r n a : Nat) :
    countEq r (List.replicate n (a, a)) = n * (if a = r then 1 else 0) := by
  induction n with
  | zero => simp [countEq]
  | succ n ih => rw [List.replicate_succ, countEq, ih]; split_ifs <;> simp_all <;> ring

lemma countParity_rep (b n a : Nat) :
    countParity b (List.replicate n (a, a)) = n * (if a % 2 = b then 1 else 0) := by
  induction n with
  | zero => simp [countParity]
  | succ n ih => rw [List.replicate_succ, countParity, ih]; split_ifs <;> simp_all <;> ring

lemma selmerMoment_rep (p n a : Nat) :
    selmerMoment p (List.replicate n (a, a)) = n * p ^ a := by
  induction n with
  | zero => simp [selmerMoment]
  | succ n ih => rw [List.replicate_succ, selmerMoment, ih]; ring

lemma ge_bound (p k : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    p ^ k * countGe k S ≤ selmerMoment p S := by
  induction S with
  | nil => simp [countGe, selmerMoment]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [countGe, selmerMoment]
    split_ifs with h
    · have : p ^ k ≤ p ^ a := Nat.pow_le_pow_right (by omega) h
      nlinarith
    · rw [zero_add]; omega

lemma ge2_bound (p : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    (p ^ 2 - 1) * countGe 2 S + S.length ≤ selmerMoment p S := by
  have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
  induction S with
  | nil => simp [countGe, selmerMoment]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [countGe, selmerMoment, List.length_cons]
    split_ifs with h
    · have : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) h
      have e : (p ^ 2 - 1) * (1 + countGe 2 l) = (p ^ 2 - 1) + (p ^ 2 - 1) * countGe 2 l := by ring
      omega
    · have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
      simp; omega

lemma par_bound (p r : Nat) (hp : 2 ≤ p) (hr : 2 ≤ r) (S : List (Nat × Nat)) :
    countParity 0 S + p * countParity 1 S + (p ^ r - p ^ (r % 2)) * countEq r S
      ≤ selmerMoment p S := by
  have hpr : p ^ (r % 2) ≤ p ^ r := Nat.pow_le_pow_right (by omega) (Nat.mod_le _ _)
  induction S with
  | nil => simp [countParity, countEq, selmerMoment]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [countParity, countEq, selmerMoment]
    have key : (if a % 2 = 0 then 1 else 0) + p * (if a % 2 = 1 then 1 else 0)
        + (p ^ r - p ^ (r % 2)) * (if a = r ∧ b = r then 1 else 0) ≤ p ^ a := by
      by_cases hab : a = r ∧ b = r
      · obtain ⟨ha, hb⟩ := hab
        have e : (if a = r ∧ b = r then 1 else 0) = 1 := if_pos ⟨ha, hb⟩
        rw [e, ha]
        rcases Nat.mod_two_eq_zero_or_one r with h | h
        · have h1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ (by omega)
          rw [h, pow_zero]; generalize p ^ r = q at h1 ⊢; norm_num; omega
        · have h1 : p ≤ p ^ r := by
            calc p = p ^ 1 := by ring
              _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) (by omega)
          rw [h, pow_one]; generalize p ^ r = q at h1 ⊢; norm_num; omega
      · simp only [hab, if_false, mul_zero, add_zero]
        rcases Nat.mod_two_eq_zero_or_one a with h | h
        · simp [h]; exact Nat.one_le_pow _ _ (by omega)
        · simp [h]
          have : a ≠ 0 := by rintro rfl; simp at h
          calc p = p ^ 1 := by ring
            _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [key, ih]

lemma par_bound2 (p : Nat) (hp : 2 ≤ p) (S : List (Nat × Nat)) :
    countParity 0 S + p * countParity 1 S + (p ^ 2 - 1) * countGe 2 S
      ≤ selmerMoment p S := by
  induction S with
  | nil => simp [countParity, countGe, selmerMoment]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [countParity, countGe, selmerMoment]
    have key : (if a % 2 = 0 then 1 else 0) + p * (if a % 2 = 1 then 1 else 0)
        + (p ^ 2 - 1) * (if 2 ≤ a then 1 else 0) ≤ p ^ a := by
      have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      by_cases ha : 2 ≤ a
      · rcases Nat.mod_two_eq_zero_or_one a with h | h
        · simp [h, ha]
          have : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
          omega
        · simp [h, ha]
          have h3 : 3 ≤ a := by omega
          have : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right (by omega) h3
          have : p + p ^ 2 ≤ p ^ 3 := by nlinarith
          omega
      · interval_cases a <;> simp
    nlinarith [key, ih]

lemma length_eq (S : List (Nat × Nat)) : S.length = countParity 0 S + countParity 1 S := by
  induction S with
  | nil => simp [countParity]
  | cons x l ih =>
    obtain ⟨a, b⟩ := x
    simp only [countParity, List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h] <;> omega

lemma natAbs_bound (w : Nat) (A B : Int) (hw : 1 ≤ w) (hAB : ¬ (A = 0 ∧ B = 0))
    (hA : (w : Int) ^ 4 ∣ A) (hB : (w : Int) ^ 6 ∣ B) : w ≤ A.natAbs + B.natAbs := by
  by_cases h : A = 0
  · have hB0 : B ≠ 0 := fun hb => hAB ⟨h, hb⟩
    have : w ^ 6 ∣ B.natAbs := by
      rw [← Int.natCast_dvd]; exact_mod_cast hB
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hB0) this
    have : w ≤ w ^ 6 := Nat.le_self_pow (by norm_num) w
    omega
  · have : w ^ 4 ∣ A.natAbs := by
      rw [← Int.natCast_dvd]; exact_mod_cast hA
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) this
    have : w ≤ w ^ 4 := Nat.le_self_pow (by norm_num) w
    omega

lemma scale (A B u : Int) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
      naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B := by
  constructor
  · simp only [weierstrassDisc]; ring
  · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow]
    rw [← Nat.mul_max_mul_left]
    congr 1 <;> ring

end OMA.P_mo_173626

open OMA.S_mo_173626 OMA.P_mo_173626 in
/-- Elementary counting: per-curve weight inequalities, explicit extremal samples, maximal scaling u via Nat.findGreatest. -/
theorem OMA.solution : type_of% @OMA.S_mo_173626.main := by
  refine ⟨scale, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B hD
    have hAB : ¬ (A = 0 ∧ B = 0) := by
      rintro ⟨rfl, rfl⟩; simp [weierstrassDisc] at hD
    set N := A.natAbs + B.natAbs
    let P : Nat → Prop := fun u => 1 ≤ u ∧ (u : Int) ^ 4 ∣ A ∧ (u : Int) ^ 6 ∣ B
    have hP1 : P 1 := ⟨le_refl _, by simp, by simp⟩
    have hN : 1 ≤ N := natAbs_bound 1 A B le_rfl hAB (by simp) (by simp)
    have hspec : P (Nat.findGreatest P N) := Nat.findGreatest_spec hN hP1
    set u := Nat.findGreatest P N with hu
    obtain ⟨hu1, ⟨A0, hA0⟩, ⟨B0, hB0⟩⟩ := hspec
    refine ⟨u, A0, B0, hu1, hA0, hB0, ?_, ?_, ?_⟩
    · intro h0
      apply hD
      rw [hA0, hB0, (scale A0 B0 u).1, h0, mul_zero]
    · intro v hv ⟨⟨A1, hA1⟩, ⟨B1, hB1⟩⟩
      have hPuv : P (u * v) := ⟨Nat.one_le_iff_ne_zero.mpr (by positivity),
        ⟨A1, by rw [hA0, hA1]; push_cast; ring⟩, ⟨B1, by rw [hB0, hB1]; push_cast; ring⟩⟩
      have hle : u * v ≤ N := natAbs_bound _ A B hPuv.1 hAB hPuv.2.1 hPuv.2.2
      have hlt : u < u * v := by nlinarith
      exact Nat.findGreatest_is_greatest hlt hle hPuv
    · have := (scale A0 B0 u).2
      rw [hA0, hB0, this]
      simp only [Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (by positivity)
  · intro t
    constructor
    · simp only [weierstrassDisc]; ring
    · simp only [naiveHeight, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg]
      norm_num
      ring_nf
      simp
  · intro p hp S
    exact ⟨fun k => ge_bound p k hp S, ge2_bound p hp S⟩
  · intro p r hp hr S h0 h1 hM
    have hl := length_eq S
    have b1 := par_bound p r hp hr S
    have b2 := par_bound2 p hp S
    constructor
    · nlinarith
    · nlinarith
  · intro p r hp hr
    have hp2 : p * p ≤ p ^ r := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr
    have hr0 : (0 : Nat) ≠ r := by omega
    have hr1 : (1 : Nat) ≠ r := by omega
    rcases Nat.even_or_odd' r with ⟨k, hk | hk⟩
    · have hr2 : r % 2 = 0 := by omega
      have hpp : p + 2 ≤ p ^ r := by nlinarith
      obtain ⟨b, hb⟩ : ∃ b, p ^ r = b + p + 2 := ⟨p ^ r - p - 2, by omega⟩
      refine ⟨List.replicate (p + 1) (r, r) ++ List.replicate b (0, 0) ++ List.replicate (b + p + 1) (1, 1),
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [List.length_append, List.length_replicate, countParity_append, countParity_rep,
          countEq_append, countEq_rep, selmerMoment_append, selmerMoment_rep, hr2, hb] <;>
        simp [hr0, hr1]
      all_goals (first | omega | (ring_nf; done) | nlinarith | (rw [show b + 2 * p + 1 - p = b + p + 1 by omega]; ring))
    · have hr2 : r % 2 = 1 := by omega
      have hr3 : 3 ≤ r := by omega
      have hp3 : p * p * p ≤ p ^ r := by
        calc p * p * p = p ^ 3 := by ring
          _ ≤ p ^ r := Nat.pow_le_pow_right (by omega) hr3
      have hpp : 2 * p + 1 ≤ p ^ r := by nlinarith
      obtain ⟨b, hb⟩ : ∃ b, p ^ r = b + 2 * p + 1 := ⟨p ^ r - 2 * p - 1, by omega⟩
      refine ⟨List.replicate (p + 1) (r, r) ++ List.replicate b (1, 1) ++ List.replicate (b + p + 1) (0, 0),
        ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [List.length_append, List.length_replicate, countParity_append, countParity_rep,
          countEq_append, countEq_rep, selmerMoment_append, selmerMoment_rep, hr2, hb] <;>
        simp [hr0, hr1]
      all_goals (first | omega | (ring_nf; done) | nlinarith | (rw [show b + 2 * p + 1 - p = b + p + 1 by omega]; ring))
  · intro r hr P hP
    have hr0 : (0 : Nat) ≠ r := by omega
    have hr1 : (1 : Nat) ≠ r := by omega
    set M := P.sum ^ r with hM
    have hle : ∀ p ∈ P, p ^ r ≤ M := fun p hp => Nat.pow_le_pow_left (List.le_sum_of_mem hp) r
    rcases Nat.even_or_odd' r with ⟨k, hk | hk⟩
    · have hr2 : r % 2 = 0 := by omega
      refine ⟨[(r, r)] ++ List.replicate M (0, 0) ++ List.replicate (M + 1) (1, 1),
        ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [List.length_append, List.length_replicate, countParity_append, countParity_rep,
          countEq_append, countEq_rep, selmerMoment_append, selmerMoment_rep, hr2] <;>
        simp [countParity, countEq, selmerMoment, hr0, hr1, hr2]
      all_goals try omega
      intro p hp
      have := hle p hp
      generalize p ^ r = q at this ⊢
      nlinarith
    · have hr2 : r % 2 = 1 := by omega
      refine ⟨[(r, r)] ++ List.replicate M (1, 1) ++ List.replicate (M + 1) (0, 0),
        ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [List.length_append, List.length_replicate, countParity_append, countParity_rep,
          countEq_append, countEq_rep, selmerMoment_append, selmerMoment_rep, hr2] <;>
        simp [countParity, countEq, selmerMoment, hr0, hr1, hr2]
      all_goals try omega
      intro p hp
      have := hle p hp
      generalize p ^ r = q at this ⊢
      nlinarith
  · intro p D hp hD
    refine ⟨D * (p + 1), fun S hS hM => ?_⟩
    have h1 := ge_bound p (D * (p + 1)) hp S
    have h2 : D * (p + 1) < p ^ (D * (p + 1)) := Nat.lt_pow_self (by omega)
    set c := countGe (D * (p + 1)) S
    set Q := p ^ (D * (p + 1))
    by_contra hc
    push Not at hc
    have : (p + 1) * S.length * D < Q * S.length := by nlinarith
    nlinarith
