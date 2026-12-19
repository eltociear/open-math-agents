import OMAStatements.S_mo_287595
/-- By naturality E_A(a) is the image of E_{K[X]}(X) under X ↦ a; units of K[X] are constants,
and evaluating at 0 shows that constant is E_K(0) = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_287595.main := by
  intro K _ E h0 hnat A _ _ a
  have hX : (E (Polynomial K) Polynomial.X : Polynomial K) = 1 := by
    obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (E (Polynomial K) Polynomial.X).isUnit
    have h1 := hnat (Polynomial K) K (Polynomial.aeval (0 : K)) Polynomial.X
    rw [← hr] at h1
    simp only [Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h0 K] at h1
    rw [← hr, h1]; simp
  have h2 := hnat (Polynomial K) A (Polynomial.aeval a) Polynomial.X
  rw [hX, map_one, Polynomial.aeval_X] at h2
  exact Units.ext h2.symm
