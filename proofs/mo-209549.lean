import OMAStatements.S_mo_209549
/-- Linear isometric equivalences preserve norms, are linear and injective; the group law gives inverses. -/
theorem OMA.solution : type_of% @OMA.S_mo_209549.main := by
  intro G X _ _ _ pi hmul hone
  refine ⟨fun g v => (pi g).norm_map v, fun g a u v => by simp, fun g v => ?_,
    fun g u v h => (pi g).injective h⟩
  rw [← hmul, inv_mul_cancel, hone]
