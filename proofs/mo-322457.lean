import OMAStatements.S_mo_322457

namespace OMA.P_mo_322457

open Algebra Module
open scoped TensorProduct

theorem not_reduced (K L : Type) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    (hne : (algebraMap K L).range ≠ ⊤) : ¬ IsReduced (L ⊗[K] L) := by
  classical
  intro inst
  apply hne
  have : Nontrivial (L ⊗[K] L) := by
    rw [← not_subsingleton_iff_nontrivial, ← rank_zero_iff (R := K), rank_tensorProduct',
      mul_eq_zero, or_self, rank_zero_iff, not_subsingleton_iff_nontrivial]
    infer_instance
  rw [← top_le_iff]
  intro x _
  obtain ⟨n, hn⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) x
  have : ExpChar (L ⊗[K] L) (ringExpChar K) := by
    refine expChar_of_injective_ringHom (algebraMap K _).injective (ringExpChar K)
  have : (1 ⊗ₜ x - x ⊗ₜ 1 : L ⊗[K] L) ^ (ringExpChar K) ^ n = 0 := by
    rw [sub_pow_expChar_pow, Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_pow, one_pow]
    obtain ⟨r, hr⟩ := hn
    rw [← hr, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  have H : (1 ⊗ₜ x : L ⊗[K] L) = x ⊗ₜ 1 := by
    exact sub_eq_zero.mp (IsNilpotent.eq_zero ⟨_, this⟩)
  by_cases h' : LinearIndependent K ![1, x]
  · have h := h'.linearIndepOn_id
    let S := h.extend (Set.subset_univ _)
    let a : S := ⟨1, h.subset_extend _ (by simp)⟩
    have ha : Basis.extend h a = 1 := by simp [a]
    let b : S := ⟨x, h.subset_extend _ (by simp)⟩
    have hb : Basis.extend h b = x := by simp [b]
    by_cases e : a = b
    · obtain rfl : 1 = x := congr_arg Subtype.val e
      exact ⟨1, map_one _⟩
    have := DFunLike.congr_fun
      (DFunLike.congr_arg ((Basis.extend h).tensorProduct (Basis.extend h)).repr H) (a, b)
    simp only [Basis.tensorProduct_repr_tmul_apply, ← ha, ← hb, Basis.repr_self, smul_eq_mul,
      Finsupp.single_apply, e, Ne.symm e, ↓reduceIte, mul_one, mul_zero, one_ne_zero] at this
  · rw [LinearIndependent.pair_iff] at h'
    simp only [not_forall, not_and, exists_prop] at h'
    obtain ⟨a, b, e, hab⟩ := h'
    have : IsUnit b := by
      rw [isUnit_iff_ne_zero]
      rintro rfl
      rw [zero_smul, ← Algebra.algebraMap_eq_smul_one, add_zero,
        (injective_iff_map_eq_zero' _).mp (algebraMap K L).injective] at e
      cases hab e rfl
    use (-this.unit⁻¹ * a)
    rw [map_mul, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, eq_neg_iff_add_eq_zero.mpr e,
      smul_neg, neg_smul, neg_neg, smul_smul, this.val_inv_mul, one_smul]

noncomputable def φ₁ : ℂ ⊗[ℝ] ℂ →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (AlgHom.id ℝ ℂ) (fun _ _ => Commute.all _ _)

noncomputable def φ₂ : ℂ ⊗[ℝ] ℂ →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) Complex.conjAe.toAlgHom (fun _ _ => Commute.all _ _)

theorem part4 : ¬ IsHomeomorph (PrimeSpectrum.comap (algebraMap ℂ (ℂ ⊗[ℝ] ℂ))) := by
  intro h
  let P₁ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  let P₂ : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker φ₂.toRingHom, RingHom.ker_isPrime _⟩
  have hsub : ∀ a b : PrimeSpectrum ℂ, a = b := by
    intro a b
    ext1
    rw [(Ideal.eq_bot_or_top a.asIdeal).resolve_right a.2.ne_top,
      (Ideal.eq_bot_or_top b.asIdeal).resolve_right b.2.ne_top]
  have hne : P₁ ≠ P₂ := by
    intro e
    have h1 : (Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I) ∈ P₁.asIdeal := by
      simp [P₁, RingHom.mem_ker, φ₁]
    rw [e] at h1
    simp [P₂, RingHom.mem_ker, φ₂] at h1
  exact hne (h.bijective.1 (hsub _ _))

end OMA.P_mo_322457

open scoped TensorProduct in
/-- Part 1 is Mathlib's universal homeomorphism for purely inseparable extensions; parts 2-3 use
`FormallyUnramified` ↔ separable for essentially finite type field extensions, the nilpotent
`1 ⊗ x - x ⊗ 1`, and reducedness of unramified algebras; part 4 exhibits the two distinct
kernels of `a ⊗ b ↦ ab` and `a ⊗ b ↦ a b̄` over the single point of `Spec ℂ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_322457.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k K R _ _ _ _ _ _
    exact PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable k K R
  · intro K L _ _ _ _ hne
    refine ⟨fun _ hFU => hne ?_, OMA.P_mo_322457.not_reduced K L hne⟩
    exact Algebra.FormallyUnramified.range_eq_top_of_isPurelyInseparable K L
  · intro K L _ _ _ _
    refine ⟨Algebra.FormallyUnramified.of_isSeparable K L, fun _ => ?_⟩
    have : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
    exact Algebra.FormallyUnramified.isReduced_of_field L (L ⊗[K] L)
  · have h1 : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
    have h2 : Algebra.IsAlgebraic ℝ ℂ := Algebra.IsAlgebraic.of_finite ℝ ℂ
    have h3 : PerfectField ℝ := inferInstance
    exact ⟨Algebra.IsAlgebraic.isSeparable_of_perfectField, OMA.P_mo_322457.part4⟩
