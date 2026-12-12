import OMAStatements.S_mo_55995
open scoped ComplexOrder in
/-- Determinants: `g^|G| = 1` and `det` is multiplicative, so `det g` is a root of unity.
Unitary trick: `H = ∑_{g ∈ G} gᴴ g` is positive definite (the `g = 1` term is `1`) and
`G`-invariant by reindexing `g ↦ g h`. -/
theorem OMA.solution : type_of% @OMA.S_mo_55995.main := by
  intro G _
  refine ⟨fun g => ?_, ?_⟩
  · have h1 : g.1.1.det ^ Fintype.card G = 1 := by
      calc g.1.1.det ^ Fintype.card G = ((g ^ Fintype.card G : G).1.1).det := by
            simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, Matrix.det_pow]
        _ = 1 := by rw [pow_card_eq_one]; simp
    exact ⟨h1, Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_ne_zero⟩
  · classical
    set H : Matrix (Fin 2) (Fin 2) ℂ := ∑ g : G, (g.1.1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * g.1.1 with hHdef
    have hPD : H.PosDef := by
      rw [hHdef, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
      have h1 : ((1 : G).1.1 : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * (1 : G).1.1 = 1 := by simp
      rw [h1]
      exact Matrix.PosDef.one.add_posSemidef
        (Matrix.posSemidef_sum _ fun g _ => Matrix.posSemidef_conjTranspose_mul_self _)
    refine ⟨H, hPD.isHermitian, fun v hv => hPD.re_dotProduct_pos hv, fun h => ?_⟩
    rw [hHdef, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => ?_)
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
