import OMAStatements.S_mo_199154
namespace OMA.P_mo_199154

theorem first_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}
    (g : Equiv.Perm X) (W : Matrix (Fin n) (Fin n) K) :
    OMA.S_mo_199154.first g W = ((Finset.univ.filter fun x => g x = x).card : K) * W.trace := by
  simp [OMA.S_mo_199154.first, Finset.sum_ite, nsmul_eq_mul]

theorem second_eq {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (n : ℕ) :
    OMA.S_mo_199154.second g n K = ((Finset.univ.filter fun x => g x = x).card : K) * n := by
  simp only [OMA.S_mo_199154.second, Matrix.trace, Matrix.diag, Matrix.of_apply,
    Fintype.sum_prod_type, Prod.mk.injEq, and_true]
  simp [Finset.sum_ite, nsmul_eq_mul, eq_comm]

end OMA.P_mo_199154

/-- Both traces equal (number of fixed points of g) times trace W resp. n, so they agree iff g is fixed-point-free or tr W = n; W = -1 gives the counterexample. -/
theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  refine ⟨?_, ?_⟩
  · intro K X _ _ _ _ g n W
    rw [OMA.P_mo_199154.first_eq, OMA.P_mo_199154.second_eq, OMA.P_mo_199154.first_eq]
    refine ⟨?_, by simp⟩
    rw [mul_eq_mul_left_iff, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp only [Finset.mem_univ, true_implies]
    tauto
  · intro K _ _
    refine ⟨-1, ?_, ?_, ?_⟩
    · rw [OMA.P_mo_199154.first_eq]; simp
    · rw [OMA.P_mo_199154.second_eq]; simp
    · rw [OMA.P_mo_199154.first_eq, OMA.P_mo_199154.second_eq]
      norm_num
