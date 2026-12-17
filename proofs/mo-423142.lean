import OMAStatements.S_mo_423142
import Mathlib.Tactic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Isomorphisms

namespace OMA.P_mo_423142
open OMA.S_mo_423142

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

theorem mem_ann (a : R) : a ∈ annIdeal R M ↔ ∀ m : M, a • m = 0 := Iff.rfl

theorem ann_eq (I : Ideal R) (r : ℕ) (hr : 1 ≤ r) (e : M ≃ₗ[R] (Fin r → R ⧸ I)) :
    I = annIdeal R M := by
  ext a
  rw [mem_ann]
  constructor
  · intro ha m
    apply e.injective
    rw [map_smul, map_zero]
    funext i
    rw [Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_mul]
  · intro ha
    have h1 := congrArg e (ha (e.symm (fun _ => 1)))
    rw [map_smul, e.apply_symm_apply, map_zero] at h1
    have h2 := congrFun h1 ⟨0, by omega⟩
    rw [Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2

def phi (I : Ideal R) (r : ℕ) : (Fin r → R) →ₗ[R] (Fin r → R ⧸ I) :=
  LinearMap.pi (fun i => (Submodule.mkQ I).comp (LinearMap.proj i))

theorem mem_ker_phi (I : Ideal R) (r : ℕ) (v : Fin r → R) :
    v ∈ LinearMap.ker (phi I r) ↔ ∀ i, v i ∈ I := by
  simp [phi, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem phi_surj (I : Ideal R) (r : ℕ) : Function.Surjective (phi I r) := by
  intro w
  refine ⟨fun i => (Submodule.mkQ_surjective I (w i)).choose, ?_⟩
  funext i
  simp only [phi, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
    Function.eval]
  exact (Submodule.mkQ_surjective I (w i)).choose_spec

noncomputable def equivOf (I : Ideal R) {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (hk : LinearMap.ker π = LinearMap.ker (phi I r)) : M ≃ₗ[R] (Fin r → R ⧸ I) :=
  (π.quotKerEquivOfSurjective hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    (phi I r).quotKerEquivOfSurjective (phi_surj I r)

theorem ann_ker {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (v : Fin r → R)
    (hv : ∀ i, v i ∈ annIdeal R M) : π v = 0 := by
  classical
  rw [pi_eq_sum_univ v, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  exact hv i _

theorem entry_le {r : ℕ} (K : Submodule R (Fin r → R)) (J : Ideal R) :
    entryIdeal K ≤ J ↔ ∀ v ∈ K, ∀ i, v i ∈ J := by
  constructor
  · intro h v hv i
    exact h (Ideal.subset_span ⟨v, hv, i, rfl⟩)
  · intro h
    rw [entryIdeal, Ideal.span_le]
    rintro a ⟨v, hv, i, rfl⟩
    exact h v hv i

theorem equiv_from {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (hπ : Function.Surjective π)
    (h : entryIdeal (LinearMap.ker π) ≤ annIdeal R M) :
    Nonempty (M ≃ₗ[R] (Fin r → R ⧸ annIdeal R M)) := by
  refine ⟨equivOf _ π hπ ?_⟩
  ext v
  rw [mem_ker_phi]
  constructor
  · intro hv i; exact (entry_le _ _).1 h v hv i
  · intro hv; exact ann_ker π v hv

/-- the canonical presentation of `(R/I)^r` pulled back along `e` -/
noncomputable def piOf (I : Ideal R) {r : ℕ} (e : M ≃ₗ[R] (Fin r → R ⧸ I)) :
    (Fin r → R) →ₗ[R] M := e.symm.toLinearMap.comp (phi I r)

theorem piOf_surj (I : Ideal R) {r : ℕ} (e : M ≃ₗ[R] (Fin r → R ⧸ I)) :
    Function.Surjective (piOf I e) := by
  intro m
  obtain ⟨v, hv⟩ := phi_surj I r (e m)
  exact ⟨v, by simp [piOf, hv]⟩

theorem piOf_ker (I : Ideal R) {r : ℕ} (e : M ≃ₗ[R] (Fin r → R ⧸ I)) (v : Fin r → R) :
    v ∈ LinearMap.ker (piOf I e) ↔ ∀ i, v i ∈ I := by
  rw [← mem_ker_phi]
  simp [piOf]

theorem piOf_entry (I : Ideal R) {r : ℕ} (hr : 1 ≤ r) (e : M ≃ₗ[R] (Fin r → R ⧸ I)) :
    entryIdeal (LinearMap.ker (piOf I e)) = I := by
  apply le_antisymm
  · rw [entry_le]
    intro v hv i
    exact (piOf_ker I e v).1 hv i
  · intro a ha
    apply Ideal.subset_span
    refine ⟨fun _ => a, (piOf_ker I e _).2 (fun _ => ha), ⟨0, by omega⟩, rfl⟩

theorem fiber_iff {r : ℕ} (π : (Fin r → R) →ₗ[R] M) (hπ : Function.Surjective π) :
    HasConstFiberRank π ↔ entryIdeal (LinearMap.ker π) ≤ (annIdeal R M).radical := by
  rw [entry_le]
  constructor
  · rintro ⟨_, h⟩ v hv i
    rw [Ideal.radical_eq_sInf]
    exact Submodule.mem_sInf.2 (fun P ⟨hle, hP⟩ => h P hP hle v hv i)
  · intro h
    refine ⟨hπ, fun P hP hle v hv i => ?_⟩
    exact (hP.radical_le_iff.2 hle) (h v hv i)

abbrev MM := ZMod 4 × ZMod 2

theorem ann4 : annIdeal ℤ MM = Ideal.span {(4 : ℤ)} := by
  ext a
  rw [mem_ann, Ideal.mem_span_singleton]
  constructor
  · intro ha
    have h := congrArg Prod.fst (ha (1, 0))
    simp only [Prod.smul_mk, Prod.fst_zero, zsmul_eq_mul, mul_one] at h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).1 h
    exact_mod_cast this
  · rintro ⟨c, rfl⟩ m
    have h4 : ((4 : ℤ) : ZMod 4) = 0 := rfl
    have h2 : ((4 : ℤ) : ZMod 2) = 0 := rfl
    ext
    · rw [Prod.smul_fst, zsmul_eq_mul, Int.cast_mul, h4, zero_mul, zero_mul, Prod.fst_zero]
    · rw [Prod.smul_snd, zsmul_eq_mul, Int.cast_mul, h2, zero_mul, zero_mul, Prod.snd_zero]

def pi4 : (Fin 2 → ℤ) →ₗ[ℤ] MM where
  toFun v := ((v 0 : ZMod 4), (v 1 : ZMod 2))
  map_add' x y := by simp
  map_smul' c x := by simp

end OMA.P_mo_423142

open OMA.S_mo_423142 OMA.P_mo_423142 in
/-- I = Ann(M) read off from (R/I)^r with r ≥ 1; presentations with kernel entries in Ann give
M ≅ (R/Ann)^r via first isomorphism theorem; radical = ⋂ primes; Z/4×Z/2 by direct computation
and cardinality 8 ≠ 4^r. -/
theorem OMA.solution : type_of% @OMA.S_mo_423142.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro R M _ _ _ I r hr ⟨e⟩
    exact ann_eq I r hr e
  · intro R M _ _ _ r hr
    refine ⟨⟨?_, fun h => ⟨_, h⟩⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨I, ⟨e⟩⟩
      have := ann_eq I r hr e
      subst this
      exact ⟨e⟩
    · rintro ⟨I, ⟨e⟩⟩
      refine ⟨piOf I e, piOf_surj I e, ?_⟩
      rw [piOf_entry I hr e]
      exact ann_eq I r hr e
    · rintro ⟨π, hπ, h⟩
      exact ⟨_, equiv_from π hπ h.le⟩
  · intro R M _ _ _ r π hπ
    exact fiber_iff π hπ
  · intro R M _ _ _ r hr
    constructor
    · rintro ⟨I, hI, ⟨e⟩⟩
      have := ann_eq I r hr e
      subst this
      refine ⟨hI, piOf _ e, piOf_surj _ e, ?_⟩
      intro P hP hle v hv i
      exact hle ((piOf_ker _ e v).1 hv i)
    · rintro ⟨hrad, π, hfr⟩
      have h := (fiber_iff π hfr.1).1 hfr
      rw [hrad] at h
      exact ⟨_, hrad, equiv_from π hfr.1 h⟩
  · refine ⟨ann4, ⟨pi4, ?_, ?_⟩, ?_⟩
    · rintro ⟨x, y⟩
      refine ⟨![(ZMod.cast x : ℤ), (ZMod.cast y : ℤ)], ?_⟩
      simp [pi4, ZMod.intCast_zmod_cast]
    · intro P hP hle v hv i
      have h4 : (4 : ℤ) ∈ P := hle (by rw [ann4]; exact Ideal.mem_span_singleton_self 4)
      have h2 : (2 : ℤ) ∈ P := by
        rcases hP.mem_or_mem (show (2 : ℤ) * 2 ∈ P by norm_num; exact h4) with h | h <;> exact h
      have hv' : ((v 0 : ZMod 4), (v 1 : ZMod 2)) = 0 := hv
      simp only [Prod.mk_eq_zero] at hv'
      have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 hv'.1
      have d1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hv'.2
      fin_cases i
      · obtain ⟨c, hc⟩ := d0
        show v 0 ∈ P
        rw [hc]
        have : ((4 : ℕ) : ℤ) * c = 2 * (2 * c) := by push_cast; ring
        rw [this]; exact P.mul_mem_right _ h2
      · obtain ⟨c, hc⟩ := d1
        show v 1 ∈ P
        rw [hc]
        exact P.mul_mem_right _ h2
    · intro r ⟨I, ⟨e⟩⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · have : ((1, 0) : MM) = 0 := e.injective (Subsingleton.elim _ _)
        exact absurd this (by decide)
      · have := ann_eq I r hr e
        rw [ann4] at this
        subst this
        have hc := Nat.card_congr e.toEquiv
        rw [Nat.card_congr (Equiv.piCongrRight fun _ => (Int.quotientSpanEquivZMod 4).toEquiv),
          Nat.card_fun, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card, Fintype.card_fin] at hc
        have h44 : Fintype.card (ZMod (Int.natAbs 4)) = 4 := ZMod.card 4
        rw [h44] at hc
        rcases r with _ | _ | r
        · omega
        · norm_num at hc
        · rw [pow_succ, pow_succ] at hc; omega
