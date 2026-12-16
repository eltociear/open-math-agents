import OMAStatements.S_mo_469838

namespace OMA.P_mo_469838

def M (p : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => p i.succ j - p 0 j

lemma wvs (p : Fin 4 → Fin 3 → ℝ) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 0) (k : Fin 3) :
    (Finset.univ.weightedVSub p w) k = ∑ i, w i * p i k := by
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply]
  simp

lemma ai_iff (p : Fin 4 → Fin 3 → ℝ) : AffineIndependent ℝ p ↔ (M p).det ≠ 0 := by
  rw [affineIndependent_iff_of_fintype, ne_eq, ← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro h ⟨v, hv0, hv⟩
    have hw : ∑ i, (![-(v 0 + v 1 + v 2), v 0, v 1, v 2] : Fin 4 → ℝ) i = 0 := by
      simp [Fin.sum_univ_four]; ring
    have := h _ hw (by
      funext k
      rw [wvs _ _ hw]
      have := congrFun hv k
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M] at this
      simp [Fin.sum_univ_four]
      linear_combination this)
    apply hv0
    funext i
    fin_cases i
    · simpa using this 1
    · simpa using this 2
    · simpa using this 3
  · intro h w hw hs
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    apply h
    refine ⟨fun i => w i.succ, ?_, ?_⟩
    · intro hv0
      have h0 := congrFun hv0 0
      have h1 := congrFun hv0 1
      have h2 := congrFun hv0 2
      simp at h0 h1 h2
      simp [Fin.sum_univ_four] at hw
      apply hi
      fin_cases i <;> simp <;> [linarith; exact h0; exact h1; exact h2]
    · funext k
      have := congrFun hs k
      rw [wvs _ _ hw] at this
      simp [Fin.sum_univ_four] at this hw
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, M]
      have hw0 : w 0 = -(w 1 + w 2 + w 3) := by linarith
      rw [hw0] at this
      linear_combination this

end OMA.P_mo_469838

open OMA.P_mo_469838 in
/-- The determinant of the edge vectors is continuous, nonzero exactly on the space, and takes both signs. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469838.main) := by
  intro hconn
  have hcont : Continuous fun p : Fin 4 → Fin 3 → ℝ => (M p).det := by
    unfold M
    fun_prop
  have hpre := hconn.isPreconnected.image _ hcont.continuousOn
  let q1 : Fin 4 → Fin 3 → ℝ := ![0, ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let q2 : Fin 4 → Fin 3 → ℝ := ![0, ![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  have d1 : (M q1).det = 1 := by
    simp [M, q1, Matrix.det_fin_three]
  have d2 : (M q2).det = -1 := by
    simp [M, q2, Matrix.det_fin_three]
  have m1 : (M q1).det ∈ (fun p : Fin 4 → Fin 3 → ℝ => (M p).det) ''
      OMA.S_mo_469838.tetrahedronRealizations :=
    ⟨q1, (ai_iff q1).2 (by rw [d1]; norm_num), rfl⟩
  have m2 : (M q2).det ∈ (fun p : Fin 4 → Fin 3 → ℝ => (M p).det) ''
      OMA.S_mo_469838.tetrahedronRealizations :=
    ⟨q2, (ai_iff q2).2 (by rw [d2]; norm_num), rfl⟩
  have h0 := hpre.Icc_subset m2 m1 (show (0 : ℝ) ∈ Set.Icc _ _ by rw [d1, d2]; norm_num)
  obtain ⟨p, hp, hp0⟩ := h0
  exact (ai_iff p).1 hp hp0
