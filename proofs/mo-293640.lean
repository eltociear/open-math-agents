import OMAStatements.S_mo_293640
import Mathlib

open scoped TensorProduct
open TensorProduct

namespace OMA.P_mo_293640

/-- The delta function at `a`. -/
def d (k : Type) {G : Type} [Field k] [DecidableEq G] (a : G) : G → k := Pi.single a 1

section
variable {k G : Type} [Field k] [Group G] [Fintype G] [DecidableEq G]

omit [Group G] [Fintype G] in
lemma d_apply (a x : G) : d k a x = if x = a then 1 else 0 := by
  simp [d, Pi.single_apply]

omit [Group G] [Fintype G] in
lemma d_mul (a b : G) : d k a * d k b = if a = b then d k a else 0 := by
  ext x
  by_cases h : a = b
  · subst h
    by_cases hx : x = a <;> simp [d_apply, hx]
  · by_cases hx : x = a
    · subst hx
      simp [d_apply, h]
    · simp [d_apply, h, hx]

omit [Group G] in
lemma sum_d : ∑ a : G, d k a = 1 := by
  ext x
  simp [d_apply, Finset.sum_apply]

lemma sum_d_inv : ∑ a : G, d k a⁻¹ = 1 := by
  rw [← sum_d (k := k) (G := G)]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)

omit [Group G] in
lemma hom_ext {M : Type} [AddCommMonoid M] [Module k M] {f g : (G → k) →ₗ[k] M}
    (h : ∀ a : G, f (d k a) = g (d k a)) : f = g :=
  (Pi.basisFun k G).ext fun a => by
    rw [Pi.basisFun_apply]
    exact h a

/-- Comultiplication of the function algebra of a finite group. -/
noncomputable def comulL : (G → k) →ₗ[k] (G → k) ⊗[k] (G → k) :=
  (Pi.basisFun k G).constr k (fun a => ∑ c : G, d k c ⊗ₜ[k] d k (c⁻¹ * a))

lemma comulL_d (a : G) : comulL (d k a) = ∑ c : G, d k c ⊗ₜ[k] d k (c⁻¹ * a) := by
  have h : d k a = Pi.basisFun k G a := by rw [Pi.basisFun_apply]; rfl
  unfold comulL
  conv_lhs => rw [h, Module.Basis.constr_basis]

lemma coassoc_key : (TensorProduct.assoc k (G → k) (G → k) (G → k)).toLinearMap ∘ₗ
    (comulL (k := k) (G := G)).rTensor (G → k) ∘ₗ comulL =
    (comulL (k := k) (G := G)).lTensor (G → k) ∘ₗ comulL := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulL_d, map_sum, LinearMap.rTensor_tmul,
    LinearMap.lTensor_tmul, sum_tmul, tmul_sum, assoc_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft e⁻¹) _ _ fun c => ?_
  simp [mul_assoc]

lemma counit_r_key : (LinearMap.proj (R := k) (φ := fun _ : G => k) 1).rTensor (G → k) ∘ₗ comulL =
    TensorProduct.mk k k (G → k) 1 := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, comulL_d, map_sum, LinearMap.rTensor_tmul, LinearMap.proj_apply,
    TensorProduct.mk_apply]
  rw [Finset.sum_eq_single 1]
  · simp [d_apply]
  · intro c _ hc
    simp [d_apply, Ne.symm hc]
  · simp

lemma counit_l_key : (LinearMap.proj (R := k) (φ := fun _ : G => k) 1).lTensor (G → k) ∘ₗ comulL =
    (TensorProduct.mk k (G → k) k).flip 1 := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, comulL_d, map_sum, LinearMap.lTensor_tmul, LinearMap.proj_apply,
    TensorProduct.mk_apply, LinearMap.flip_apply]
  rw [Finset.sum_eq_single a]
  · simp [d_apply]
  · intro c _ hc
    have h : ¬ (1 : G) = c⁻¹ * a := by
      intro h1
      exact hc (inv_mul_eq_one.1 h1.symm)
    simp [d_apply, h]
  · simp

lemma comul_one_key : comulL (1 : G → k) = 1 := by
  have h1 : (1 : (G → k) ⊗[k] (G → k)) = ∑ c : G, ∑ b : G, d k c ⊗ₜ[k] d k b := by
    rw [Algebra.TensorProduct.one_def]
    conv_lhs => rw [← sum_d (k := k) (G := G)]
    rw [sum_tmul]
    simp only [tmul_sum]
  rw [h1]
  conv_lhs => rw [← sum_d (k := k) (G := G)]
  simp only [map_sum, comulL_d]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Fintype.sum_equiv (Equiv.mulLeft c⁻¹) _ _ fun a => rfl

lemma comul_mul_key : (LinearMap.mul k (G → k)).compr₂ comulL =
    (LinearMap.mul k ((G → k) ⊗[k] (G → k))).compl₁₂ comulL comulL := by
  apply hom_ext
  intro a
  apply hom_ext
  intro b
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', d_mul]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, comulL_d, Finset.sum_mul_sum]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, d_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · simp
  · rw [if_neg h, map_zero, comulL_d, comulL_d, Finset.sum_mul_sum]
    symm
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, d_mul, d_mul]
    by_cases hce : c = e
    · subst hce
      have h2 : ¬ c⁻¹ * a = c⁻¹ * b := by simpa using h
      simp [h2]
    · simp [hce]

/-- The antipode: precomposition with inversion. -/
noncomputable def antiL : (G → k) →ₗ[k] (G → k) := LinearMap.funLeft k k (fun x : G => x⁻¹)

omit [Fintype G] in
lemma antiL_d (a : G) : antiL (d k a) = d k a⁻¹ := by
  ext x
  simp [antiL, LinearMap.funLeft_apply, d_apply, inv_eq_iff_eq_inv]

lemma anti_r_key : LinearMap.mul' k (G → k) ∘ₗ (antiL (k := k) (G := G)).rTensor (G → k) ∘ₗ comulL =
    Algebra.linearMap k (G → k) ∘ₗ LinearMap.proj 1 := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, comulL_d, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    antiL_d, d_mul, Algebra.linearMap_apply, LinearMap.proj_apply]
  by_cases h : a = 1
  · subst h
    simp [sum_d_inv, d_apply]
  · simp [h, d_apply, Ne.symm h]

lemma anti_l_key : LinearMap.mul' k (G → k) ∘ₗ (antiL (k := k) (G := G)).lTensor (G → k) ∘ₗ comulL =
    Algebra.linearMap k (G → k) ∘ₗ LinearMap.proj 1 := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, comulL_d, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    antiL_d, d_mul, Algebra.linearMap_apply, LinearMap.proj_apply]
  by_cases h : a = 1
  · subst h
    simp [sum_d, d_apply]
  · simp [h, d_apply, Ne.symm h]

lemma comul_mul (f g : G → k) : comulL (f * g) = comulL f * comulL g := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (comul_mul_key (k := k) (G := G)) f) g
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using h

/-- The Hopf algebra of functions on a finite group. -/
noncomputable instance hopf : HopfAlgebra k (G → k) :=
  { (inferInstance : Algebra k (G → k)) with
    comul := comulL
    counit := LinearMap.proj 1
    coassoc := coassoc_key
    rTensor_counit_comp_comul := counit_r_key
    lTensor_counit_comp_comul := counit_l_key
    counit_one := rfl
    mul_compr₂_counit := LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
    comul_one := comul_one_key
    mul_compr₂_comul := comul_mul_key
    antipode := antiL
    mul_antipode_rTensor_comul := anti_r_key
    mul_antipode_lTensor_comul := anti_l_key }

/-- The comultiplication as an algebra map: the regular left coaction. -/
noncomputable def rho : (G → k) →ₐ[k] (G → k) ⊗[k] (G → k) :=
  AlgHom.ofLinearMap comulL comul_one_key comul_mul

lemma rho_d (a : G) : (rho : (G → k) →ₐ[k] _) (d k a) = ∑ c : G, d k c ⊗ₜ[k] d k (c⁻¹ * a) := comulL_d a

lemma isComod : @OMA.S_mo_293640.IsLeftComoduleAlgebra k (G → k) (G → k) _ _ hopf _ _ rho := by
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro x
    exact (TensorProduct.assoc k (G → k) (G → k) (G → k)).eq_symm_apply.2
      (LinearMap.congr_fun coassoc_key x)
  · apply LinearMap.ext
    intro x
    have h := LinearMap.congr_fun (counit_r_key (k := k) (G := G)) x
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h
    show TensorProduct.lid k (G → k)
      ((LinearMap.proj (R := k) (φ := fun _ : G => k) 1).rTensor (G → k) (comulL x)) = x
    rw [h]
    simp

lemma act_gen (φ : (G → k) →ₗ[k] k) (x : G) :
    @OMA.S_mo_293640.dualAct k (G → k) (G → k) _ _ hopf _ _ rho φ (d k x) =
      ∑ c : G, φ (d k c) • d k (c⁻¹ * x) := by
  show TensorProduct.lid k (G → k) (φ.rTensor (G → k) ((rho : (G → k) →ₐ[k] _) (d k x))) = _
  rw [rho_d]
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

lemma mul_proj (s t c : G) :
    @OMA.S_mo_293640.dualMul k (G → k) _ _ hopf (LinearMap.proj s) (LinearMap.proj t) (d k c) =
      if c = s * t then 1 else 0 := by
  show LinearMap.mul' k k (TensorProduct.map (LinearMap.proj (R := k) (φ := fun _ : G => k) s)
    (LinearMap.proj (R := k) (φ := fun _ : G => k) t) (comulL (d k c))) = _
  rw [comulL_d]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single s]
  · by_cases h : c = s * t
    · subst h
      simp [d_apply]
    · have h2 : ¬ t = s⁻¹ * c := by
        intro h3
        apply h
        rw [h3]
        simp
      simp [d_apply, h, h2]
  · intro e _ he
    simp [d_apply, Ne.symm he]
  · simp

lemma act_proj (s x : G) :
    @OMA.S_mo_293640.dualAct k (G → k) (G → k) _ _ hopf _ _ rho (LinearMap.proj s) (d k x) =
      d k (s⁻¹ * x) := by
  rw [act_gen, Finset.sum_eq_single s]
  · simp [d_apply]
  · intro c _ hc
    simp [d_apply, Ne.symm hc]
  · simp

lemma act_mulproj (s t x : G) :
    @OMA.S_mo_293640.dualAct k (G → k) (G → k) _ _ hopf _ _ rho
      (@OMA.S_mo_293640.dualMul k (G → k) _ _ hopf (LinearMap.proj s) (LinearMap.proj t)) (d k x) =
      d k ((s * t)⁻¹ * x) := by
  rw [act_gen]
  simp only [mul_proj]
  rw [Finset.sum_eq_single (s * t)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

end

end OMA.P_mo_293640

/-- For `H = A = Fun(S₃, ℚ)` with the regular left coaction, evaluations at two non-commuting
permutations `s, t` give `(ev_s * ev_t) ▷ δ₁ = δ_{(st)⁻¹} ≠ δ_{(ts)⁻¹} = ev_s ▷ (ev_t ▷ δ₁)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293640.main) := by
  intro h
  have h2 := (@h ℚ _ (Equiv.Perm (Fin 3) → ℚ) _ OMA.P_mo_293640.hopf
    (show Module.Finite ℚ (Equiv.Perm (Fin 3) → ℚ) from inferInstance)
    (Equiv.Perm (Fin 3) → ℚ) _ _ OMA.P_mo_293640.rho OMA.P_mo_293640.isComod).2
    (LinearMap.proj (Equiv.swap 0 1)) (LinearMap.proj (Equiv.swap 1 2)) (OMA.P_mo_293640.d ℚ 1)
  rw [OMA.P_mo_293640.act_mulproj, OMA.P_mo_293640.act_proj, OMA.P_mo_293640.act_proj] at h2
  have h3 := congr_fun h2 ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * 1)
  rw [OMA.P_mo_293640.d_apply, OMA.P_mo_293640.d_apply, if_pos rfl, if_neg (by decide)] at h3
  exact one_ne_zero h3
