import OMAStatements.S_mo_329982
import Mathlib

open TensorProduct

namespace OMA.P_mo_329982

theorem part1 : OMA.S_mo_329982.part1_pid_fg_projective_tensor_free := by
  intro R P _ _ _ _ _ _ _ _
  have : Module.Free R P := inferInstance
  refine ⟨R, inferInstance, inferInstance, Module.finrank R P, inferInstance, inferInstance,
    Module.finrank_pos, ⟨?_⟩⟩
  exact TensorProduct.rid R P ≪≫ₗ (Module.finBasis R P).equivFun

theorem part2 : OMA.S_mo_329982.part2_tensor_rank_one_fg_projective := by
  intro R P Q _ _ _ _ _ ⟨e⟩
  have : Module.Invertible R P :=
    Module.Invertible.left (e ≪≫ₗ LinearEquiv.funUnique (Fin 1) R R)
  exact ⟨inferInstance, inferInstance⟩

theorem part3 : OMA.S_mo_329982.part3_domain_rank_divisibility := by
  intro R P Q _ _ _ _ _ _ d hd ⟨e⟩
  have e1 := TensorProduct.AlgebraTensorModule.distribBaseChange R (FractionRing R) P Q
  have e2 : FractionRing R ⊗[R] (P ⊗[R] Q) ≃ₗ[FractionRing R] FractionRing R ⊗[R] (Fin d → R) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (FractionRing R) (FractionRing R)) e
  rw [← Module.finrank_tensorProduct, ← e1.finrank_eq, e2.finrank_eq, Module.finrank_baseChange,
    Module.finrank_fin_fun]

/-- The explicit splitting `R × R → I × J`. -/
noncomputable def psi {R : Type} [CommRing R] (I J : Ideal R) (a u v : R)
    (hu : u ∈ I) (hv : v ∈ J) (haI : a ∈ I) (haJ : a ∈ J) : (R × R) →ₗ[R] (I × J) :=
  LinearMap.prod
    (LinearMap.codRestrict I (u • LinearMap.fst R R R + a • LinearMap.snd R R R) (fun c => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, smul_eq_mul]
      exact I.add_mem (I.mul_mem_right _ hu) (I.mul_mem_right _ haI)))
    (LinearMap.codRestrict J (v • LinearMap.fst R R R - a • LinearMap.snd R R R) (fun c => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, smul_eq_mul]
      exact J.sub_mem (J.mul_mem_right _ hv) (J.mul_mem_right _ haJ)))

theorem psi_bij {R : Type} [CommRing R] (I J : Ideal R) (a u v : R)
    (hu : u ∈ I) (hv : v ∈ J) (haI : a ∈ I) (haJ : a ∈ J) (huv : u + v = 1)
    (hIJ : I * J = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) :
    Function.Bijective (psi I J a u v hu hv haI haJ) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨r, s⟩ h
    have h1 : u * r + a * s = 0 := congrArg (fun z : I × J => (z.1 : R)) h
    have h2 : v * r - a * s = 0 := congrArg (fun z : I × J => (z.2 : R)) h
    have hr : r = 0 := by linear_combination h1 + h2 - r * huv
    subst hr
    have hs : s * a = 0 := by linear_combination h1
    have hs0 : s = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).1 hs
    rw [hs0]
    rfl
  · rintro ⟨x, y⟩
    have hmem : (x : R) * v - u * (y : R) ∈ I * J :=
      Ideal.sub_mem _ (Ideal.mul_mem_mul x.2 hv) (Ideal.mul_mem_mul hu y.2)
    rw [hIJ, Ideal.mem_span_singleton'] at hmem
    obtain ⟨s, hs⟩ := hmem
    refine ⟨((x : R) + (y : R), s), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change u * ((x : R) + (y : R)) + a * s = (x : R)
      linear_combination hs + (x : R) * huv
    · apply Subtype.ext
      change v * ((x : R) + (y : R)) - a * s = (y : R)
      linear_combination -hs + (y : R) * huv

theorem tensor_equiv {R : Type} [CommRing R] (I J : Ideal R) (a : R)
    [Module.Flat R I] (hIJ : I * J = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) :
    Nonempty ((I ⊗[R] J) ≃ₗ[R] R) := by
  have hfac : Submodule.mulMap I J =
      I.subtype ∘ₗ (TensorProduct.rid R I).toLinearMap ∘ₗ LinearMap.lTensor I J.subtype := by
    apply TensorProduct.ext'
    intro x y
    simp [mul_comm]
  have hinj : Function.Injective (Submodule.mulMap I J) := by
    rw [hfac]
    refine (Submodule.subtype_injective I).comp ((TensorProduct.rid R I).injective.comp ?_)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.subtype_injective J)
  have hrange : LinearMap.range (Submodule.mulMap I J) = Ideal.span {a} := by
    rw [Submodule.mulMap_range]
    exact hIJ
  let g : R →ₗ[R] LinearMap.range (Submodule.mulMap I J) :=
    LinearMap.codRestrict _ (LinearMap.toSpanSingleton R R a) (fun r => by
      rw [hrange]
      exact Ideal.mem_span_singleton'.2 ⟨r, rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro r hr
      have : r * a = 0 := congrArg Subtype.val hr
      exact (mul_right_mem_nonZeroDivisors_eq_zero_iff ha).1 this
    · rintro ⟨z, hz⟩
      have hz' := hz
      rw [hrange, Ideal.mem_span_singleton'] at hz'
      obtain ⟨r, hr⟩ := hz'
      exact ⟨r, Subtype.ext hr⟩
  exact ⟨LinearEquiv.ofInjective _ hinj ≪≫ₗ (LinearEquiv.ofBijective g hg).symm⟩

/-- Four copies of `R` as functions on `Fin 4`. -/
def fourEquiv (R : Type) [CommRing R] : ((R × R) × (R × R)) ≃ₗ[R] (Fin 4 → R) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun f := ((f 0, f 1), (f 2, f 3))
  map_add' p q := by
    ext i
    fin_cases i <;> rfl
  map_smul' c p := by
    ext i
    fin_cases i <;> rfl
  left_inv p := rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl

theorem proj_of_equiv {R : Type} [CommRing R] (I J : Ideal R) (ψ : (R × R) ≃ₗ[R] (I × J)) :
    Module.Projective R I :=
  Module.Projective.of_split (M := R × R)
    (ψ.symm.toLinearMap ∘ₗ LinearMap.inl R I J)
    (LinearMap.fst R I J ∘ₗ ψ.toLinearMap) (by
      apply LinearMap.ext
      intro x
      exact congrArg (fun z : I × J => z.1) (ψ.apply_symm_apply (x, 0)))

theorem assemble {R : Type} [CommRing R] (I J : Ideal R) (ψ : (R × R) ≃ₗ[R] (I × J))
    (eIJ : (I ⊗[R] J) ≃ₗ[R] R) :
    Nonempty (((R × I) ⊗[R] (R × J)) ≃ₗ[R] (Fin 4 → R)) := by
  have e1 : ((R × I) ⊗[R] (R × J)) ≃ₗ[R] ((R × I) ⊗[R] R) × ((R × I) ⊗[R] J) :=
    TensorProduct.prodRight R R (R × I) R J
  have e2 : ((R × I) ⊗[R] R) ≃ₗ[R] (R × I) := TensorProduct.rid R (R × I)
  have e3 : ((R × I) ⊗[R] J) ≃ₗ[R] (R ⊗[R] J) × (I ⊗[R] J) := TensorProduct.prodLeft R R R I J
  have e4 : ((R ⊗[R] J) × (I ⊗[R] J)) ≃ₗ[R] (J × R) :=
    LinearEquiv.prodCongr (TensorProduct.lid R J) eIJ
  have e5 : (J × R) ≃ₗ[R] (R × J) := LinearEquiv.prodComm R J R
  have e6 : ((R × I) × (R × J)) ≃ₗ[R] ((R × R) × (I × J)) :=
    LinearEquiv.prodProdProdComm R R I R J
  have e7 : ((R × R) × (I × J)) ≃ₗ[R] ((R × R) × (R × R)) :=
    LinearEquiv.prodCongr (LinearEquiv.refl R (R × R)) ψ.symm
  have e345 : ((R × I) ⊗[R] J) ≃ₗ[R] (R × J) := e3 ≪≫ₗ e4 ≪≫ₗ e5
  have e12 : ((R × I) ⊗[R] (R × J)) ≃ₗ[R] ((R × I) × (R × J)) :=
    e1 ≪≫ₗ LinearEquiv.prodCongr e2 e345
  exact ⟨e12 ≪≫ₗ e6 ≪≫ₗ e7 ≪≫ₗ fourEquiv R⟩

theorem part4' (R : Type) [CommRing R] (I J : Ideal R) (a : R)
    (hsup : I ⊔ J = ⊤) (hIJ : I * J = Ideal.span {a}) (ha : a ∈ nonZeroDivisors R) :
    Nonempty (((R × I) ⊗[R] (R × J)) ≃ₗ[R] (Fin 4 → R)) := by
  obtain ⟨u, hu, v, hv, huv⟩ := Ideal.isCoprime_iff_exists.1 (Ideal.isCoprime_iff_sup_eq.2 hsup)
  have haIJ : a ∈ I * J := by
    rw [hIJ]
    exact Ideal.mem_span_singleton_self a
  have haI : a ∈ I := Ideal.mul_le_left haIJ
  have haJ : a ∈ J := Ideal.mul_le_right haIJ
  have ψ : (R × R) ≃ₗ[R] (I × J) :=
    LinearEquiv.ofBijective (psi I J a u v hu hv haI haJ)
      (psi_bij I J a u v hu hv haI haJ huv hIJ ha)
  have hproj : Module.Projective R I := proj_of_equiv I J ψ
  obtain ⟨eIJ⟩ := tensor_equiv I J a hIJ ha
  exact assemble I J ψ eIJ

theorem part4 : OMA.S_mo_329982.part4_higher_rank_comaximal_invertible :=
  fun R _ I J a hsup hIJ ha => part4' R I J a hsup hIJ ha

end OMA.P_mo_329982

/-- Over a PID take Q = R; a tensor inverse makes P an invertible module; ranks multiply after base change to the fraction field; and for comaximal I, J with principal regular product, I × J is free of rank two and I ⊗ J is isomorphic to IJ = (a), which is free of rank one. -/
theorem OMA.solution : type_of% @OMA.S_mo_329982.main :=
  ⟨OMA.P_mo_329982.part1, OMA.P_mo_329982.part2, OMA.P_mo_329982.part3, OMA.P_mo_329982.part4⟩
