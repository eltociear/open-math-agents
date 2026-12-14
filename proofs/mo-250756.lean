import OMAStatements.S_mo_250756
import Mathlib

open OMA.S_mo_250756 in
/-- Triangle inequality plus termwise bounds give both Hoelder inequalities; equality is attained by a coordinate vector at an index of maximal |y i| and by the sign vector of y. -/
theorem OMA.solution : type_of% @OMA.S_mo_250756.main := by
  intro n y
  have hsup : ∀ i, |y i| ≤ lInfNorm y := fun i =>
    Finset.le_sup' (fun i => |y i|) (Finset.mem_univ i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x i| * lInfNorm y := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsup i) (abs_nonneg _))
      _ = lOneNorm x * lInfNorm y := by rw [lOneNorm, Finset.sum_mul]
  · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |y i|)
    refine ⟨Pi.single j 1, ?_, ?_⟩
    · rw [lOneNorm, Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, one_mul]
        exact hj.symm
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
  · intro x hx
    calc |∑ i, x i * y i| ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |y i| := Finset.sum_le_sum (fun i _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hx i))
  · refine ⟨fun i => if 0 ≤ y i then 1 else -1, ?_, ?_⟩
    · intro i
      show |if 0 ≤ y i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> simp
    · have h : ∑ i, (if 0 ≤ y i then (1 : ℝ) else -1) * y i = ∑ i, |y i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [abs_of_neg (not_le.1 h)]; ring
      show |∑ i, (if 0 ≤ y i then (1 : ℝ) else -1) * y i| = lOneNorm y
      rw [h, lOneNorm]
      exact abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)
