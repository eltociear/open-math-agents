import OMAStatements.S_mo_46346

namespace OMA.P_mo_46346

theorem coord_sq {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (b : Module.Basis (Fin n) K A) (x : Fin n → K) (k : Fin n) :
    b.equivFun (b.equivFun.symm x * b.equivFun.symm x) k =
      ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k := by
  simp only [Module.Basis.equivFun_symm_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]

theorem sq_zero_iff {K A : Type} [Field K] [CommRing A] [Algebra K A] {n : ℕ}
    (b : Module.Basis (Fin n) K A) (x : Fin n → K) :
    b.equivFun.symm x * b.equivFun.symm x = 0 ↔
      ∀ k, ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k = 0 := by
  constructor
  · intro h k; rw [← coord_sq, h]; simp
  · intro h
    apply b.equivFun.injective
    funext k
    rw [coord_sq, h k]; simp

end OMA.P_mo_46346

/-- The quadric system says (∑ xᵢ bᵢ)² = 0; a finite-dimensional commutative algebra is semisimple
iff it is reduced iff it has no nonzero square-zero elements. -/
theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  constructor
  · intro hs x hx
    have hy := (OMA.P_mo_46346.sq_zero_iff b x).2 hx
    have h0 : b.equivFun.symm x = 0 :=
      (isReduced_iff_pow_one_lt 2 one_lt_two).1 inferInstance _ (by rw [pow_two]; exact hy)
    have := congrArg b.equivFun h0
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  · intro h
    have : IsArtinianRing A := IsArtinianRing.of_finite K A
    have : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun y hy => by
      have hx := h (b.equivFun y) ((OMA.P_mo_46346.sq_zero_iff b _).1
        (by rw [LinearEquiv.symm_apply_apply, ← pow_two]; exact hy))
      simpa using congrArg b.equivFun.symm hx
    exact IsArtinianRing.isSemisimpleRing_of_isReduced A
