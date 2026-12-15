import OMAStatements.S_mo_299328

namespace OMA.P_mo_299328
open Set OMA.S_mo_299328
open scoped ENNReal

noncomputable def seg (c : ℝ) : ℝ → Plane := fun t => WithLp.toLp 2 (t, c)

lemma seg_dist (c s t : ℝ) : dist (seg c s) (seg c t) = dist s t := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [seg, Real.sqrt_sq_eq_abs, Real.dist_eq]

lemma len_ge (γ : ℝ → Plane) : ENNReal.ofReal ‖winding γ‖ ≤ curveLength γ := by
  have := eVariationOn.edist_le γ (s := Icc (0:ℝ) 1) (x := 1) (y := 0) (by simp) (by simp)
  rw [edist_dist, dist_eq_norm] at this
  exact this

lemma seg_len (c : ℝ) : curveLength (seg c) = 1 := by
  apply le_antisymm
  · have h : LipschitzOnWith 1 (seg c) univ :=
      LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun s t => by
        simp [seg_dist])
    have := h.comp_eVariationOn_le (g := id) (s := Icc (0:ℝ) 1) (mapsTo_univ _ _)
    simpa [curveLength] using this
  · have := len_ge (seg c)
    have hw : winding (seg c) = WithLp.toLp 2 (1, 0) := by
      simp only [winding, seg]; rw [← WithLp.toLp_sub]; simp
    have hn : ‖winding (seg c)‖ = 1 := by
      rw [← dist_zero_right, winding, dist_eq_norm, sub_zero, ← dist_eq_norm, seg_dist]
      simp
    rw [hn] at this
    simpa using this

end OMA.P_mo_299328

open OMA.P_mo_299328 in
/-- Horizontal segments realize length one; length dominates the norm of the winding vector (triangle inequality). -/
theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    obtain ⟨c', rfl⟩ := QuotientAddGroup.mk_surjective c
    refine ⟨seg c', ⟨?_, ?_⟩, ?_, seg_len c', ?_⟩
    · exact (Continuous.continuousOn (by unfold seg; fun_prop))
    · simp [OMA.S_mo_299328.project, seg]
    · simp only [OMA.S_mo_299328.winding, seg, OMA.S_mo_299328.horizontalStep]; rw [← WithLp.toLp_sub]; simp
    · ext ⟨u, v⟩
      simp only [OMA.S_mo_299328.curveImage, OMA.S_mo_299328.horizontalSlice, Set.mem_image,
        Function.comp_apply, OMA.S_mo_299328.project, seg, Set.mem_setOf_eq]
      constructor
      · rintro ⟨t, -, h⟩
        obtain ⟨-, h2⟩ := Prod.mk.inj h
        rw [← h2]; rfl
      · rintro rfl
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
        refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
        exact Prod.ext (AddCircle.coe_fract x) rfl
  · intro n γ w _ hsum
    have key : (1 : ℝ) ≤ ∑ i, |(w i : ℝ)| * ‖OMA.S_mo_299328.winding (γ i)‖ := by
      have h1 : ‖OMA.S_mo_299328.horizontalStep‖ = 1 := by
        rw [WithLp.prod_norm_eq_of_L2]; simp [OMA.S_mo_299328.horizontalStep]
      rw [← h1, ← hsum]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      simp only [norm_smul, Real.norm_eq_abs]
    calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (∑ i, |(w i : ℝ)| * ‖OMA.S_mo_299328.winding (γ i)‖) :=
          ENNReal.ofReal_le_ofReal key
      _ = ∑ i, ENNReal.ofReal |(w i : ℝ)| * ENNReal.ofReal ‖OMA.S_mo_299328.winding (γ i)‖ := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _)]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by gcongr; exact len_ge _
  · intro h
    have : ((0 : AddCircle (1:ℝ)), (0 : AddCircle (1:ℝ))) ∈ OMA.S_mo_299328.horizontalSlice 0 := rfl
    rw [h] at this
    simp only [OMA.S_mo_299328.horizontalSlice, Set.mem_setOf_eq] at this
    have h2 := this.symm
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨m, hm⟩ := h2
    simp at hm
    have : (2 * m : ℝ) = 1 := by linarith
    have h3 : (2 * m : ℤ) = 1 := by exact_mod_cast this
    omega
