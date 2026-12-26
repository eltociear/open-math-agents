import OMAStatements.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002
import Mathlib

namespace OMA.P_groth_bsc_0002

open IsLocalRing

lemma algK_mem {K L Ω : Type} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra L Ω]
    [Algebra K Ω] [IsScalarTower K L Ω] (V : ValuationSubring L) [Algebra K V]
    [IsScalarTower K V L] (W : ValuationSubring Ω) (hWV : W.comap (algebraMap L Ω) = V)
    (c : K) : algebraMap K Ω c ∈ W := by
  have h1 : algebraMap K L c ∈ V := by
    rw [IsScalarTower.algebraMap_apply K V L]; exact (algebraMap K V c).2
  rw [← hWV] at h1
  rw [IsScalarTower.algebraMap_apply K L Ω]
  exact ValuationSubring.mem_comap.1 h1

lemma iE_mem {K E Ω : Type} [Field K] [Field E] [Field Ω] [Algebra K E] [Algebra K Ω]
    [Algebra.IsAlgebraic K E] (W : ValuationSubring Ω) (hK : ∀ c : K, algebraMap K Ω c ∈ W)
    (i : E →ₐ[K] Ω) (e : E) : i e ∈ W := by
  have hint : IsIntegral K e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
  have h2 : IsIntegral W (i e) := by
    refine IsIntegral.map_of_comp_eq ((algebraMap K Ω).codRestrict W hK) i.toRingHom ?_ hint
    ext c
    simp
  have hv : W.valuation.Integers W :=
    ⟨Subtype.val_injective, fun w => (W.valuation_le_one_iff _).2 w.2,
      fun {x} h => ⟨⟨x, (W.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  exact (W.valuation_le_one_iff _).1 (hv.isIntegral_iff_v_le_one.1 h2)

end OMA.P_groth_bsc_0002

open OMA.P_groth_bsc_0002 IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_grothendieck_s_birational_section_conjecture_over_finitely_g_p_0002.main := by
  intro K L E Ω _ _ _ _ _ _ _ _ _ _ _ _ i Γ s V _ _ _ W hWV hcomm hD I
  have : Algebra.IsAlgebraic K E := IsAlgClosure.isAlgebraic
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  have hK := algK_mem (K := K) V W hWV
  have hiE : ∀ e : E, i e ∈ W := iE_mem W hK i
  have hθmem : ∀ a : V, algebraMap L Ω (a : L) ∈ W := fun a => by
    have : (a : L) ∈ W.comap (algebraMap L Ω) := by rw [hWV]; exact a.2
    exact ValuationSubring.mem_comap.1 this
  let θ : V →+* W := ((algebraMap L Ω).comp V.subtype).codRestrict W hθmem
  have hθloc : IsLocalHom θ := by
    refine ⟨fun a ha => ?_⟩
    obtain ⟨u, hu⟩ := ha
    have h1 : ((u : W) : Ω) * ((u⁻¹ : Wˣ) : W) = 1 := by
      exact congrArg Subtype.val u.mul_inv
    have hu' : ((u : W) : Ω) = algebraMap L Ω (a : L) := congrArg Subtype.val hu
    have ha0 : (a : L) ≠ 0 := by
      intro h0; rw [hu', h0, map_zero, zero_mul] at h1; exact zero_ne_one h1
    have hmem' : (a : L)⁻¹ ∈ W.comap (algebraMap L Ω) := by
      apply ValuationSubring.mem_comap.2
      rw [map_inv₀, ← hu', ← eq_inv_of_mul_eq_one_right h1]; exact ((u⁻¹ : Wˣ) : W).2
    have hmem : (a : L)⁻¹ ∈ V := by rw [hWV] at hmem'; exact hmem'
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (by simp [ha0])⟩
  let χ : ResidueField V →+* ResidueField W := ResidueField.map θ
  let ψ : E →+* ResidueField W := (residue W).comp (i.toRingHom.codRestrict W hiE)
  have hψinj : Function.Injective ψ := ψ.injective
  have hc : ∀ c : K, ψ (algebraMap K E c) = χ (algebraMap K (ResidueField V) c) := by
    intro c
    rw [IsScalarTower.algebraMap_apply K V (ResidueField V), ResidueField.algebraMap_eq,
      ResidueField.map_residue]
    show residue W ((i.toRingHom.codRestrict W hiE) (algebraMap K E c)) = _
    congr 1
    apply Subtype.ext
    show i (algebraMap K E c) = algebraMap L Ω (algebraMap V L (algebraMap K V c))
    rw [← IsScalarTower.algebraMap_apply K V L, ← IsScalarTower.algebraMap_apply K L Ω,
      AlgHom.commutes]
  have hrange : ∀ z, χ z ∈ ψ.range := by
    intro z
    have hz : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    have hp0 : minpoly K z ≠ 0 := minpoly.ne_zero hz
    have hsplit : ((minpoly K z).map (algebraMap K E)).Splits := IsAlgClosed.splits _
    have hne : (minpoly K z).map (algebraMap K E) ≠ 0 := Polynomial.map_ne_zero hp0
    refine hsplit.mem_range_of_isRoot hne ?_
    have hcomp : ψ.comp (algebraMap K E) = χ.comp (algebraMap K (ResidueField V)) :=
      RingHom.ext hc
    rw [Polynomial.IsRoot, Polynomial.map_map, hcomp, ← Polynomial.map_map, Polynomial.eval_map,
      Polynomial.eval₂_hom, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
  let eψ : E ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun a b h => hψinj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  let φ0 : ResidueField V →+* E := (eψ.symm : ψ.range →+* E).comp (χ.codRestrict ψ.range hrange)
  have hφ0 : ∀ z, ψ (φ0 z) = χ z := fun z =>
    congrArg Subtype.val (eψ.apply_symm_apply ⟨χ z, hrange z⟩)
  let φE : ResidueField V →ₐ[K] E := AlgHom.mk φ0 (fun c => hψinj (by
    show ψ (φ0 _) = _
    rw [hφ0, hc]))
  have hfix : ∀ (γ : Γ) (z : ResidueField V), γ.val (φ0 z) = φ0 z := by
    intro γ z
    apply hψinj
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    have hg : s γ ∈ W.decompositionSubgroup L := hD ⟨γ, rfl⟩
    let d : W.decompositionSubgroup L := ⟨s γ, hg⟩
    have h1 : ψ (γ.val (φ0 (residue V a))) = d • ψ (φ0 (residue V a)) := by
      show residue W ((i.toRingHom.codRestrict W hiE) (γ.val (φ0 (residue V a)))) =
        d • residue W ((i.toRingHom.codRestrict W hiE) (φ0 (residue V a)))
      rw [← IsLocalRing.ResidueField.residue_smul]
      congr 1
      apply Subtype.ext
      exact (hcomm γ _).symm
    rw [h1, hφ0, ResidueField.map_residue, ← IsLocalRing.ResidueField.residue_smul]
    congr 1
    apply Subtype.ext
    exact (s γ).commutes _
  have hdisj : Disjoint s.range I := by
    rw [Subgroup.disjoint_def]
    rintro x ⟨γ, rfl⟩ hx
    obtain ⟨d, hdI, hdx⟩ := Subgroup.mem_map.1 hx
    have hdx' : (d : Ω ≃ₐ[L] Ω) = s γ := hdx
    have hd1 : ∀ r : ResidueField W, d • r = r := fun r => by
      have := congrArg (fun f => f r) (MonoidHom.mem_ker.1 hdI); simpa using this
    have hγ : γ = 1 := by
      apply Subtype.ext
      apply AlgEquiv.ext; intro e
      apply hψinj
      have : ψ (γ.val e) = d • ψ e := by
        show residue W ((i.toRingHom.codRestrict W hiE) (γ.val e)) =
          d • residue W ((i.toRingHom.codRestrict W hiE) e)
        rw [← IsLocalRing.ResidueField.residue_smul]
        congr 1
        apply Subtype.ext
        show i (γ.val e) = (d : Ω ≃ₐ[L] Ω) (i e)
        rw [hdx']; exact (hcomm γ e).symm
      rw [this, hd1]; rfl
    rw [hγ, map_one]
  have hnorm : s.range ≤ Subgroup.normalizer I := by
    have hInorm : (W.inertiaSubgroup L).Normal := MonoidHom.normal_ker _
    have hle : I ≤ W.decompositionSubgroup L := Subgroup.map_subtype_le _
    have hsub : I.subgroupOf (W.decompositionSubgroup L) = W.inertiaSubgroup L :=
      Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _
    have : (I.subgroupOf (W.decompositionSubgroup L)).Normal := by rw [hsub]; exact hInorm
    exact hD.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hle).1 this)
  let H := Γ.toSubgroup
  let Fix := IntermediateField.fixedField H
  have hcl : IsClosed (H : Set (E ≃ₐ[K] E)) := Γ.isClosed
  have hfixsub : Fix.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  have hfd : FiniteDimensional K Fix :=
    (InfiniteGalois.isOpen_iff_finite Fix).1 (by rw [hfixsub]; exact Γ.isOpen)
  have hrank : Module.finrank K Fix = H.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfixsub]
  have hmem : ∀ z, φE z ∈ Fix.toSubalgebra := fun z =>
    (IntermediateField.mem_fixedField_iff _ _).2 (fun γ hγ => hfix ⟨γ, hγ⟩ z)
  let φ : ResidueField V →ₐ[K] Fix := φE.codRestrict Fix.toSubalgebra hmem
  letI : Algebra (ResidueField V) Fix := φ.toRingHom.toAlgebra
  have : IsScalarTower K (ResidueField V) Fix :=
    IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have : Module.Finite (ResidueField V) Fix := Module.Finite.of_restrictScalars_finite K _ _
  have hfdV : FiniteDimensional K (ResidueField V) := FiniteDimensional.left K (ResidueField V) Fix
  have hdvd : Module.finrank K (ResidueField V) ∣ H.index := by
    rw [← hrank, ← Module.finrank_mul_finrank K (ResidueField V) Fix]; exact dvd_mul_right _ _
  refine ⟨hnorm, hdisj, ⟨φ⟩, hfdV, hdvd, fun hΓ => ?_⟩
  have h1 : Module.finrank K (ResidueField V) = 1 := by
    have : H.index = 1 := by
      show Γ.toSubgroup.index = 1
      rw [hΓ]; exact Subgroup.index_top
    exact Nat.dvd_one.1 (this ▸ hdvd)
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h1
