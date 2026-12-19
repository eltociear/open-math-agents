import OMAStatements.S_mo_373619

namespace OMA.P_mo_373619
open OMA.S_mo_373619 Polynomial

theorem conic_eq {R : Type} [CommRing R] (t : Fin 8 → R) :
    conic t = X ^ 2 + (Polynomial.C (MvPolynomial.C (t 3) * MvPolynomial.X 0 +
      MvPolynomial.C (t 4) * MvPolynomial.X 1) * X +
      Polynomial.C (MvPolynomial.C (t 5) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (t 6) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (t 7) * MvPolynomial.X 1 ^ 2)) := by
  simp only [conic]; ring

theorem conic_monic {R : Type} [CommRing R] (t : Fin 8 → R) : (conic t).Monic := by
  rw [conic_eq]
  exact Polynomial.monic_X_pow_add Polynomial.degree_linear_lt

theorem conic_degree {R : Type} [CommRing R] [Nontrivial R] (t : Fin 8 → R) :
    (conic t).degree = 2 := by
  rw [conic_eq]
  have h : (Polynomial.C (MvPolynomial.C (t 3) * MvPolynomial.X 0 +
      MvPolynomial.C (t 4) * MvPolynomial.X 1) * X +
      Polynomial.C (MvPolynomial.C (t 5) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (t 6) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (t 7) * MvPolynomial.X 1 ^ 2) : Polynomial (MvPolynomial (Fin 2) R)).degree <
      (X ^ 2 : Polynomial (MvPolynomial (Fin 2) R)).degree := by
    rw [Polynomial.degree_X_pow]; exact_mod_cast Polynomial.degree_linear_lt
  rw [Polynomial.degree_add_eq_left_of_degree_lt h, Polynomial.degree_X_pow]
  rfl

end OMA.P_mo_373619

open OMA.S_mo_373619 in
/-- Division by the monic conic commutes with the specialization `eval₂Hom f s`, so divisibility
is the vanishing of the specialized remainder, i.e. of the images of the ideal generators. -/
theorem OMA.solution : type_of% @OMA.S_mo_373619.main := by
  intro K _ _ δ F _ _ A _ f s
  classical
  let φ : Params K →+* A := MvPolynomial.eval₂Hom f s
  let Φ : PlanePoly (Params K) →+* PlanePoly A := Polynomial.mapRingHom (MvPolynomial.map φ)
  have hsec : Φ (planeSection MvPolynomial.C MvPolynomial.X F) = planeSection f s F := by
    unfold planeSection
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    refine congrArg₂ (fun a b => MvPolynomial.eval₂Hom a b F) ?_ ?_
    · apply RingHom.ext; intro k
      simp [Φ, φ, scalar]
    · funext i
      fin_cases i <;> simp [Φ, φ, planeCoords, u, v, scalar]
  have hcon : Φ (conic MvPolynomial.X) = conic s := by
    simp [Φ, φ, conic]
  have hrem : Φ (chartRemainder F) = planeSection f s F %ₘ conic s := by
    rw [← hsec, ← hcon]
    simp only [chartRemainder, Φ, Polynomial.coe_mapRingHom]
    exact Polynomial.map_modByMonic _ (OMA.P_mo_373619.conic_monic _)
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd (OMA.P_mo_373619.conic_monic s), ← hrem]
  have hdeg : ∀ n, 2 ≤ n → (chartRemainder F).coeff n = 0 := by
    intro n hn
    apply Polynomial.coeff_eq_zero_of_degree_lt
    calc (chartRemainder F).degree < (conic (MvPolynomial.X : Fin 8 → Params K)).degree :=
          Polynomial.degree_modByMonic_lt _ (OMA.P_mo_373619.conic_monic _)
      _ = 2 := OMA.P_mo_373619.conic_degree _
      _ ≤ n := by exact_mod_cast hn
  constructor
  · intro h0
    have hker : chartIdeal F ≤ RingHom.ker φ := by
      rw [chartIdeal, Ideal.span_le]
      rintro _ ⟨⟨i, m⟩, rfl⟩
      have := congrArg (fun p => (p.coeff i.val).coeff m) h0
      simpa [Φ, Polynomial.coeff_map, MvPolynomial.coeff_map] using this
    refine ⟨Ideal.Quotient.lift _ φ (fun a ha => RingHom.mem_ker.mp (hker ha)), ?_, ?_⟩
    · exact RingHom.ext fun a => by rw [RingHom.comp_apply, Ideal.Quotient.lift_mk]
    · intro g hg
      apply Ideal.Quotient.ringHom_ext
      rw [hg]
      exact (RingHom.ext fun a => by rw [RingHom.comp_apply, Ideal.Quotient.lift_mk]).symm
  · rintro ⟨g, hg, -⟩
    ext n m
    simp only [Φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, MvPolynomial.coeff_map,
      Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hn : n < 2
    · have hmem : ((chartRemainder F).coeff n).coeff m ∈ chartIdeal F :=
        Ideal.subset_span ⟨(⟨n, hn⟩, m), rfl⟩
      rw [show φ = g.comp (Ideal.Quotient.mk _) from hg.symm, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
    · rw [hdeg n (by omega)]; simp
