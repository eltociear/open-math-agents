import OMAStatements.S_mo_352851
open CategoryTheory CategoryTheory.Abelian DerivedCategory CategoryTheory.Pretriangulated

namespace OMA.P_mo_352851

theorem gen {C : Type 1} [Category.{1} C] [Abelian C]
    [HasDerivedCategory.{1} C] [HasExt.{0} C] (Z A B : C) (r : ℕ) (κ : Ext.{0} B A (r + 2))
    (K : DerivedCategory C) (p : K ⟶ (singleFunctor C 0).obj B)
    (δ : ((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk p κ.hom δ ∈ distTriang _) (n : ℕ) :
    (OMA.S_mo_352851.edge Z p n).range = (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).ker ∧
      Nonempty ((Ext.{0} Z A (n + (r + 2)) ⧸ (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).range) ≃+
        (OMA.S_mo_352851.edge Z p (n + 1)).ker) := by
  set S := (singleFunctor C 0).obj Z
  set T := Triangle.mk p κ.hom δ
  let F := preadditiveCoyoneda.obj (Opposite.op S)
  have hn1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 := F.homologySequence_exact₂ T hT (n : ℤ)
  have e3 := F.homologySequence_exact₃ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn1
  have e1 := F.homologySequence_exact₁ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn1
  rw [ShortComplex.ab_exact_iff] at e1 e2 e3
  have key2 : ∀ y : S ⟶ ((singleFunctor C 0).obj B)⟦(n : ℤ)⟧, y ≫ κ.hom⟦(n : ℤ)⟧' = 0 →
      ∃ z : S ⟶ K⟦(n : ℤ)⟧, z ≫ p⟦(n : ℤ)⟧' = y := fun y hy => e2 y hy
  -- shift isos
  have hc : (((r + 2 : ℕ) : ℤ)) + (n : ℤ) = ((n + (r + 2) : ℕ) : ℤ) := by push_cast; ring
  let ι := (shiftFunctorAdd' (DerivedCategory C) (((r + 2 : ℕ) : ℤ)) (n : ℤ)
    ((n + (r + 2) : ℕ) : ℤ) hc).app ((singleFunctor C 0).obj A)
  let j := (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) (n : ℤ) ((n + 1 : ℕ) : ℤ)
    (by push_cast; ring)).inv.app K
  have hD : ∀ w : S ⟶ (((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧)⟦(n : ℤ)⟧,
      (F.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) hn1) w = w ≫ δ⟦(n : ℤ)⟧' ≫ j := by
    intro w
    exact preadditiveCoyoneda_homologySequenceδ_apply T _ _ hn1 w
  have key3 : ∀ w : S ⟶ (((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧)⟦(n : ℤ)⟧,
      w ≫ δ⟦(n : ℤ)⟧' ≫ j = 0 → ∃ y : S ⟶ ((singleFunctor C 0).obj B)⟦(n : ℤ)⟧,
        y ≫ κ.hom⟦(n : ℤ)⟧' = w := by
    intro w hw
    exact e3 w ((hD w).trans hw)
  have key1 : ∀ v : S ⟶ K⟦((n + 1 : ℕ) : ℤ)⟧, v ≫ p⟦((n + 1 : ℕ) : ℤ)⟧' = 0 →
      ∃ w : S ⟶ (((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧)⟦(n : ℤ)⟧,
        w ≫ δ⟦(n : ℤ)⟧' ≫ j = v := by
    intro v hv
    obtain ⟨w, hw⟩ := e1 v hv
    exact ⟨w, (hD w).symm.trans hw⟩
  have z1 : ∀ w : S ⟶ (((singleFunctor C 0).obj A)⟦((r + 2 : ℕ) : ℤ)⟧)⟦(n : ℤ)⟧,
      (w ≫ δ⟦(n : ℤ)⟧' ≫ j) ≫ p⟦((n + 1 : ℕ) : ℤ)⟧' = 0 := by
    intro w
    have := ConcreteCategory.congr_hom (F.homologySequenceδ_comp T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) hn1) w
    rw [← hD w]
    exact this
  have z2 : p ≫ κ.hom = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have z3 : κ.hom ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hd : ∀ x : Ext.{0} Z B n, (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2)) x).hom =
      x.hom ≫ κ.hom⟦(n : ℤ)⟧' ≫ ι.inv := by
    intro x
    show (x.comp κ rfl).hom = _
    rw [Ext.comp_hom]
    rfl
  have hedge : ∀ (m : ℕ) (z : ShiftedHom S K (m : ℤ)),
      (OMA.S_mo_352851.edge Z p m z).hom = z ≫ p⟦(m : ℤ)⟧' := by
    intro m z
    show (Ext.homAddEquiv.symm (z ≫ p⟦(m : ℤ)⟧')).hom = _
    rw [← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
  let φ : Ext.{0} Z A (n + (r + 2)) →+ ShiftedHom S K ((n + 1 : ℕ) : ℤ) :=
    (Preadditive.rightComp _ (ι.hom ≫ δ⟦(n : ℤ)⟧' ≫ j)).comp Ext.homAddEquiv.toAddMonoidHom
  have hφ : ∀ y, φ y = (y.hom ≫ ι.hom) ≫ δ⟦(n : ℤ)⟧' ≫ j := by
    intro y
    simp only [Category.assoc]
    rfl
  have hker : (κ.postcomp Z (rfl : n + (r + 2) = n + (r + 2))).range = φ.ker := by
    ext y
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hφ, hd]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Functor.map_comp_assoc, z3, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    · intro hy
      rw [hφ] at hy
      obtain ⟨x', hx'⟩ := key3 _ hy
      refine ⟨Ext.homAddEquiv.symm x', Ext.ext ?_⟩
      rw [hd, ← Category.assoc, ← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply, hx']
      simp
  have hrange : φ.range = (OMA.S_mo_352851.edge Z p (n + 1)).ker := by
    ext v
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      apply Ext.ext
      rw [hedge, Ext.zero_hom, hφ]
      exact z1 _
    · intro hv
      have hv' : v ≫ p⟦((n + 1 : ℕ) : ℤ)⟧' = 0 := by
        rw [← hedge, hv, Ext.zero_hom]
      obtain ⟨w, hw⟩ := key1 v hv'
      refine ⟨Ext.homAddEquiv.symm (w ≫ ι.inv), ?_⟩
      rw [hφ, ← Ext.homAddEquiv_apply, AddEquiv.apply_symm_apply]
      simpa using hw
  refine ⟨?_, ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    ((QuotientAddGroup.quotientKerEquivRange φ).trans (AddEquiv.addSubgroupCongr hrange))⟩⟩
  ext x
  simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨z, rfl⟩
    apply Ext.ext
    rw [hd, hedge, Ext.zero_hom]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, z2, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
  · intro hx
    have hx' : x.hom ≫ κ.hom⟦(n : ℤ)⟧' = 0 := by
      have := congrArg Ext.hom hx
      rw [hd, Ext.zero_hom] at this
      have := congrArg (· ≫ ι.hom) this
      simpa using this
    obtain ⟨z, hz⟩ := key2 _ hx'
    exact ⟨z, Ext.ext ((hedge n z).trans hz)⟩

end OMA.P_mo_352851

theorem OMA.solution : type_of% @OMA.S_mo_352851.main := by
  intro X _ A B r κ K p δ hT d n
  exact OMA.P_mo_352851.gen _ A B r κ K p δ hT n
