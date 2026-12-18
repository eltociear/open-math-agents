import OMAStatements.S_mo_456431
namespace OMA.P_mo_456431
open MeasureTheory Set OMA.S_mo_456431

noncomputable def proj : Point → (Fin 2 → ℝ) := fun p => ![p.2.1, p.2.2]

lemma proj_lip : LipschitzWith 1 proj := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  simp only [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  fin_cases i
  · simp only [proj]
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · simp only [proj]
    rw [Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)

lemma pos_of_sub (S : Set Point) (h : ∀ y z : ℝ, |y| ≤ 1/2 → |z| ≤ 1/2 → ((2 : ℝ), y, z) ∈ S) :
    0 < μH[2] S := by
  have hsub : Icc (fun _ : Fin 2 => -(1/2 : ℝ)) (fun _ => 1/2) ⊆ proj '' S := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨((2 : ℝ), q 0, q 1), h _ _ (abs_le.2 ⟨hq1 0, hq2 0⟩) (abs_le.2 ⟨hq1 1, hq2 1⟩), ?_⟩
    funext i; fin_cases i <;> rfl
  have h1 : 0 < μH[2] (proj '' S) := by
    have hc : ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by simp
    rw [← hc, hausdorffMeasure_pi_real]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Icc_pi]
    norm_num
  have h2 := proj_lip.hausdorffMeasure_image_le (d := 2) (by norm_num) S
  simp at h2
  exact lt_of_lt_of_le h1 h2

end OMA.P_mo_456431

open MeasureTheory Set OMA.S_mo_456431 in
/-- A 2×1×1 box and its quarter turn share all data but differ in surface; a box glued to the x = 2 face separates them, and two unit cubes touching at a corner meet in a point. -/
theorem OMA.solution : type_of% @OMA.S_mo_456431.main := by
  refine ⟨⟨⟨0, 2, 1, 1, by norm_num, false⟩, ⟨0, 2, 1, 1, by norm_num, true⟩,
    ⟨(3, 0, 0), 1, 1/2, 1/2, by norm_num, false⟩, ?_, ?_, ?_⟩,
    ⟨⟨0, 1, 1, 1, by norm_num, false⟩, ⟨(2, 2, 2), 1, 1, 1, by norm_num, false⟩, ?_, ?_⟩⟩
  · simp only [data, Prod.mk.injEq, true_and]
    funext v w
    simp only [squaredDist, vertex]
    simp only [Bool.false_eq_true, if_false, if_true, Prod.fst_add, Prod.snd_add]
    ring
  · rw [Set.disjoint_left]
    rintro p ⟨h1, h2, h3, -⟩ ⟨h4, -, -, -⟩
    simp at h1 h4
    have := abs_le.1 h1; have := abs_le.1 h4
    linarith
  · apply OMA.P_mo_456431.pos_of_sub
    intro y z hy hz
    refine ⟨?_, ?_⟩
    · simp only [surface, Set.mem_ofPred_eq]
      norm_num
      refine ⟨by linarith, by linarith⟩
    · simp only [surface, Set.mem_ofPred_eq]
      norm_num
      refine ⟨hy, hz⟩
  · refine ⟨((1 : ℝ), (1 : ℝ), (1 : ℝ)), ?_, ?_⟩ <;> norm_num [surface]
  · have hs : surface ⟨0, 1, 1, 1, by norm_num, false⟩ ∩
        surface ⟨(2, 2, 2), 1, 1, 1, by norm_num, false⟩ ⊆ {((1 : ℝ), (1 : ℝ), (1 : ℝ))} := by
      rintro ⟨x, y, z⟩ ⟨⟨h1, h2, h3, -⟩, ⟨h4, h5, h6, -⟩⟩
      simp at h1 h2 h3 h4 h5 h6
      rw [abs_le] at h1 h2 h3 h4 h5 h6
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      refine ⟨by linarith, by linarith, by linarith⟩
    have := Measure.nullSingletonClass_hausdorff Point (d := 2) (by norm_num)
    exact measure_mono_null hs (measure_singleton _)
