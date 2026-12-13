import OMAStatements.S_mo_272931
import Mathlib

/-- Contract ω with the basis of Γ to get a functional on H/Γ; completing the basis by a vector outside Γ shows this map is injective (ω is a multiple of the determinant) and surjective. -/
theorem OMA.solution : type_of% @OMA.S_mo_272931.main := by
  intro K H _ _ _ _ h hdim Γ b
  classical
  have hvΓ : ∀ i : Fin h, (b i : H) ∈ Γ := fun i => (b i).2
  have hspan : Submodule.span K (Set.range (fun i : Fin h => (b i : H))) = Γ := by
    have e : Set.range (fun i : Fin h => (b i : H)) = Γ.subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [e, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hli : LinearIndependent K (fun i : Fin h => (b i : H)) :=
    b.linearIndependent.map' Γ.subtype (Submodule.ker_subtype Γ)
  have hs : ∀ w : H, (Fin.snoc (fun i : Fin h => (b i : H)) w : Fin (h + 1) → H) =
      Function.update (Fin.snoc (fun i : Fin h => (b i : H)) (0 : H)) (Fin.last h) w :=
    fun w => (Fin.update_snoc_last _ _ _).symm
  have hzero : ∀ (ω : AlternatingMap K H K (Fin (h + 1))) (w : H), w ∈ Γ →
      ω (Fin.snoc (fun i : Fin h => (b i : H)) w) = 0 := by
    intro ω w hw
    apply ω.map_linearDependent
    rw [linearIndependent_finSnoc]
    rintro ⟨_, hnot⟩
    exact hnot (by rw [hspan]; exact hw)
  let L : AlternatingMap K H K (Fin (h + 1)) → (H →ₗ[K] K) := fun ω =>
    { toFun := fun w => ω (Fin.snoc (fun i : Fin h => (b i : H)) w)
      map_add' := fun x y => by rw [hs, hs x, hs y, ω.map_update_add]
      map_smul' := fun c x => by rw [hs, hs x, ω.map_update_smul]; rfl }
  have hL : ∀ ω, Γ ≤ LinearMap.ker (L ω) := fun ω w hw => LinearMap.mem_ker.2 (hzero ω w hw)
  let Φ : AlternatingMap K H K (Fin (h + 1)) →ₗ[K] ((H ⧸ Γ) →ₗ[K] K) :=
    { toFun := fun ω => Γ.liftQ (L ω) (hL ω)
      map_add' := fun ω₁ ω₂ => by
        apply LinearMap.ext
        intro q
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Γ q
        rfl
      map_smul' := fun c ω => by
        apply LinearMap.ext
        intro q
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Γ q
        rfl }
  have hΦ : ∀ (ω : AlternatingMap K H K (Fin (h + 1))) (w : H),
      Φ ω (Submodule.Quotient.mk w) = ω (Fin.snoc (fun i : Fin h => (b i : H)) w) :=
    fun ω w => rfl
  have hne : Γ ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank K Γ = h := by
      rw [Module.finrank_eq_card_basis b]; simp
    rw [htop, finrank_top, hdim] at h1
    omega
  obtain ⟨w0, -, hw0⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hne)
  have hli' : LinearIndependent K
      (Fin.snoc (fun i : Fin h => (b i : H)) w0 : Fin (h + 1) → H) :=
    linearIndependent_finSnoc.2 ⟨hli, by rw [hspan]; exact hw0⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli' (by simp [hdim])
  have hB : (B : Fin (h + 1) → H) = Fin.snoc (fun i : Fin h => (b i : H)) w0 :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hBc : ∀ i : Fin h, B i.castSucc = (b i : H) := fun i => by rw [hB]; simp
  have hBl : B (Fin.last h) = w0 := by rw [hB]; simp
  have hq : ∀ w : H, (Submodule.Quotient.mk w : H ⧸ Γ) =
      B.repr w (Fin.last h) • Submodule.Quotient.mk w0 := by
    intro w
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have hx := B.sum_repr w
    rw [Fin.sum_univ_castSucc] at hx
    simp only [hBc, hBl] at hx
    have e : w - B.repr w (Fin.last h) • w0 = ∑ i : Fin h, B.repr w i.castSucc • (b i : H) := by
      rw [sub_eq_iff_eq_add]; exact hx.symm
    rw [e]
    exact Γ.sum_mem (fun i _ => Γ.smul_mem _ (hvΓ i))
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    have h1 : ω B = 0 := by
      rw [hB, ← hΦ, hω]; rfl
    rw [AlternatingMap.eq_smul_basis_det B ω, h1, zero_smul]
  have hsurj : Function.Surjective Φ := by
    intro φ
    refine ⟨φ (Submodule.Quotient.mk w0) • B.det, ?_⟩
    apply LinearMap.ext
    intro q
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective Γ q
    rw [hq w, map_smul, map_smul, map_smul]
    congr 1
    rw [LinearMap.smul_apply, hΦ, ← hB, B.det_self, smul_eq_mul, mul_one]
  exact ⟨LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun ω w => hΦ ω w⟩
