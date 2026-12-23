import OMAStatements.S_mo_61568

namespace OMA.P_mo_61568

noncomputable def rho : Representation ℂ ℂˣ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* Module.End ℂ ℂ).comp (Units.coeHom ℂ)

lemma rho_apply (g : ℂˣ) (x : ℂ) : rho g x = (g : ℂ) * x := by
  simp [rho, Module.algebraMap_end_apply]

noncomputable def iso : Subrepresentation rho ≃o Submodule ℂ ℂ where
  toFun s := s.toSubmodule
  invFun p := ⟨p, fun g v hv => by rw [rho_apply]; exact p.smul_mem _ hv⟩
  left_inv s := by rfl
  right_inv p := by rfl
  map_rel_iff' := Iff.rfl

lemma irred : rho.IsIrreducible := by
  have : IsSimpleOrder (Submodule ℂ ℂ) := IsSimpleModule.toIsSimpleOrder
  exact iso.isSimpleOrder_iff.mpr this

lemma act (k : ℕ) (g : ℂˣ) (x : TensorPower ℂ k ℂ) :
    OMA.S_mo_61568.tensorPowerAction rho k g x = ((g : ℂ) ^ k) • x := by
  have h : OMA.S_mo_61568.tensorPowerAction rho k g = ((g : ℂ) ^ k) • LinearMap.id := by
    unfold OMA.S_mo_61568.tensorPowerAction
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro m
    have hm : (fun i : Fin k => rho g (m i)) = fun i => (g : ℂ) • m i := by
      funext i; rw [rho_apply, smul_eq_mul]
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, hm,
      MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      LinearMap.smul_apply, LinearMap.id_apply]
  rw [h]; rfl

end OMA.P_mo_61568

/-- Disproof: the scalar character of ℂˣ on ℂ is irreducible, but 2 acts on the k-th tensor power by 2^k ≠ 1, so there is no nonzero fixed vector. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61568.main) := by
  intro H
  obtain ⟨k, hk, v, f, hfv, hv, -⟩ := H ℂˣ ℂ OMA.P_mo_61568.rho OMA.P_mo_61568.irred
  have h2 := hv (Units.mk0 (2 : ℂ) two_ne_zero)
  rw [OMA.P_mo_61568.act] at h2
  have hne : ((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ) ^ k ≠ 1 := by
    simp only [Units.val_mk0]
    intro h
    have : ((2 : ℝ) ^ k : ℝ) = 1 := by exact_mod_cast h
    have h1 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hv0 : v = 0 := by
    have : (((Units.mk0 (2 : ℂ) two_ne_zero : ℂˣ) : ℂ) ^ k - 1) • v = 0 := by
      rw [sub_smul, h2, one_smul, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  rw [hv0, map_zero] at hfv
  exact zero_ne_one hfv
