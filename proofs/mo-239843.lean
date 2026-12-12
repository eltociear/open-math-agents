import OMAStatements.S_mo_239843
import Mathlib

open scoped TensorProduct

namespace OMA.P_mo_239843
open OMA.S_mo_239843

theorem part1 (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁)
    (M : Type) [AddCommGroup M] [Module A M] :
    Function.Bijective (unitMap B M) ↔
      (Function.Injective (baseChangeMap A B₀ M) ∧
        LinearMap.range (baseChangeMap A B₀ M) = LinearMap.ker (cosimplicialDiff B M)) := by
  have hval : ∀ m, ((unitMap B M m : LinearMap.ker (cosimplicialDiff B M)) : B₀ ⊗[A] M) =
      baseChangeMap A B₀ M m := fun m => rfl
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, le_antisymm ?_ ?_⟩
    · intro m1 m2 h
      exact hinj (Subtype.ext h)
    · rintro x ⟨m, rfl⟩
      rw [← hval]
      exact (unitMap B M m).2
    · intro x hx
      obtain ⟨m, hm⟩ := hsurj ⟨x, hx⟩
      exact ⟨m, by rw [← hval, hm]⟩
  · rintro ⟨hinj, hrange⟩
    refine ⟨?_, ?_⟩
    · intro m1 m2 h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      rw [← hrange] at hx
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, Subtype.ext hm⟩

theorem part3 (A : Type) [CommRing A]
    (B₀ B₁ : Type) [CommRing B₀] [Algebra A B₀] [CommRing B₁] [Algebra A B₁]
    (B : TruncatedCosimplicialAlg A B₀ B₁) (r : B₀ →ₗ[A] A) (h : B₁ →ₗ[A] B₀)
    (hr : ∀ a : A, r (algebraMap A B₀ a) = a)
    (hd1 : ∀ b : B₀, h (B.d₁ b) = b)
    (hd0 : ∀ b : B₀, h (B.d₀ b) = algebraMap A B₀ (r b)) :
    IsUniversallyInjective A B₀ ∧
      ∀ (M : Type) [AddCommGroup M] [Module A M], Function.Bijective (unitMap B M) := by
  have hr1 : r 1 = 1 := by
    have := hr 1
    rwa [map_one] at this
  have huniv : IsUniversallyInjective A B₀ := by
    intro M _ _
    have hleft : Function.LeftInverse
        ((TensorProduct.lid A M).toLinearMap ∘ₗ r.rTensor M) (baseChangeMap A B₀ M) := by
      intro m
      change (TensorProduct.lid A M) (r.rTensor M ((1 : B₀) ⊗ₜ[A] m)) = m
      rw [LinearMap.rTensor_tmul, hr1, TensorProduct.lid_tmul, one_smul]
    exact hleft.injective
  refine ⟨huniv, ?_⟩
  intro M _ _
  rw [part1]
  refine ⟨huniv M, le_antisymm ?_ ?_⟩
  · rintro x ⟨m, rfl⟩
    exact (unitMap B M m).2
  · intro x hx
    have hx' : LinearMap.rTensor M B.d₁.toLinearMap x = LinearMap.rTensor M B.d₀.toLinearMap x := by
      have : (LinearMap.rTensor M B.d₁.toLinearMap - LinearMap.rTensor M B.d₀.toLinearMap) x = 0 :=
        hx
      rw [LinearMap.sub_apply] at this
      exact sub_eq_zero.1 this
    have e1 : h ∘ₗ B.d₁.toLinearMap = LinearMap.id := LinearMap.ext (fun b => hd1 b)
    have e0 : h ∘ₗ B.d₀.toLinearMap = (Algebra.linearMap A B₀) ∘ₗ r := LinearMap.ext (fun b => hd0 b)
    have hx1 : x = (h.rTensor M) (LinearMap.rTensor M B.d₁.toLinearMap x) := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e1, LinearMap.rTensor_id]
      rfl
    rw [hx', ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e0, LinearMap.rTensor_comp,
      LinearMap.comp_apply] at hx1
    have hy : r.rTensor M x = (1 : A) ⊗ₜ[A] (TensorProduct.lid A M (r.rTensor M x)) := by
      rw [← TensorProduct.lid_symm_apply, LinearEquiv.symm_apply_apply]
    rw [hy, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one] at hx1
    exact ⟨TensorProduct.lid A M (r.rTensor M x), hx1.symm⟩

section descent

variable {A B₀ M₀ : Type} [CommRing A] [CommRing B₀] [Algebra A B₀]
  [AddCommGroup M₀] [Module A M₀] [Module B₀ M₀] [IsScalarTower A B₀ M₀]

/-- Contract the first tensor factor by the retraction. -/
noncomputable def rho' (r : B₀ →ₗ[A] A) : B₀ ⊗[A] M₀ →ₗ[A] M₀ :=
  (TensorProduct.lid A M₀).toLinearMap ∘ₗ r.rTensor M₀

omit [Module B₀ M₀] [IsScalarTower A B₀ M₀] in
theorem rho'_tmul (r : B₀ →ₗ[A] A) (b : B₀) (m : M₀) : rho' r (b ⊗ₜ[A] m) = r b • m := by
  change (TensorProduct.lid A M₀) (r.rTensor M₀ (b ⊗ₜ[A] m)) = r b • m
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- The right-hand map in the cocycle condition. -/
noncomputable def gmap (A B₀ M₀ : Type) [CommRing A] [CommRing B₀] [Algebra A B₀]
    [AddCommGroup M₀] [Module A M₀] : B₀ ⊗[A] M₀ →ₗ[A] B₀ ⊗[A] (B₀ ⊗[A] M₀) :=
  (TensorProduct.assoc A B₀ B₀ M₀).toLinearMap ∘ₗ
    LinearMap.rTensor M₀ ((LinearMap.lTensor B₀ (Algebra.linearMap A B₀)).comp
      (TensorProduct.rid A B₀).symm.toLinearMap)

omit [Module B₀ M₀] [IsScalarTower A B₀ M₀] in
theorem gmap_tmul (b : B₀) (m : M₀) :
    gmap A B₀ M₀ (b ⊗ₜ[A] m) = b ⊗ₜ[A] ((1 : B₀) ⊗ₜ[A] m) := by
  simp [gmap]

/-- Contract the outer factor of a triple tensor. -/
noncomputable def tmap (r : B₀ →ₗ[A] A) : B₀ ⊗[A] (B₀ ⊗[A] M₀) →ₗ[A] B₀ ⊗[A] M₀ :=
  (TensorProduct.lid A (B₀ ⊗[A] M₀)).toLinearMap ∘ₗ r.rTensor (B₀ ⊗[A] M₀)

omit [Module B₀ M₀] [IsScalarTower A B₀ M₀] in
theorem tmap_tmul (r : B₀ →ₗ[A] A) (b : B₀) (z : B₀ ⊗[A] M₀) :
    tmap r (b ⊗ₜ[A] z) = r b • z := by
  change (TensorProduct.lid A (B₀ ⊗[A] M₀)) (r.rTensor (B₀ ⊗[A] M₀) (b ⊗ₜ[A] z)) = r b • z
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

theorem L1 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) :
    tmap r ∘ₗ LinearMap.lTensor B₀ (D.c.restrictScalars A) =
      (D.c.restrictScalars A) ∘ₗ rho' r := by
  apply TensorProduct.ext'
  intro b m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, tmap_tmul, rho'_tmul,
    map_smul]

omit [Module B₀ M₀] [IsScalarTower A B₀ M₀] in
theorem L2 (r : B₀ →ₗ[A] A) :
    tmap r ∘ₗ gmap A B₀ M₀ = (baseChangeMap A B₀ M₀) ∘ₗ rho' r := by
  apply TensorProduct.ext'
  intro b m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gmap_tmul, tmap_tmul, rho'_tmul]
  change r b • ((1 : B₀) ⊗ₜ[A] m) = (1 : B₀) ⊗ₜ[A] (r b • m)
  rw [TensorProduct.tmul_smul]

theorem claim1 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) (m : M₀) :
    D.c (rho' r (D.c m)) = (1 : B₀) ⊗ₜ[A] (rho' r (D.c m)) := by
  have h := congrArg (tmap r) (D.cocycle m)
  have h' : (tmap r ∘ₗ LinearMap.lTensor B₀ (D.c.restrictScalars A)) (D.c m) =
      (tmap r ∘ₗ gmap A B₀ M₀) (D.c m) := h
  rw [L1, L2] at h'
  exact h'

/-- The projection onto the descended submodule. -/
noncomputable def sigma (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) :
    M₀ →ₗ[A] descendedSubmodule D :=
  LinearMap.codRestrict (descendedSubmodule D) (rho' r ∘ₗ D.c.restrictScalars A)
    (fun m => claim1 D r m)

theorem sigma_val (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) (m : M₀) :
    ((sigma D r m : descendedSubmodule D) : M₀) = rho' r (D.c m) := rfl

theorem actionMul_tmul (b : B₀) (m : M₀) : actionMul A B₀ M₀ (b ⊗ₜ[A] m) = b • m := rfl

theorem comp_tmul (D : DescentDatum0Cusk A B₀ M₀) (b : B₀) (n : descendedSubmodule D) :
    descentComparison D (b ⊗ₜ[A] n) = b • (n : M₀) := rfl

theorem L3 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) :
    (descentComparison D).restrictScalars A ∘ₗ LinearMap.lTensor B₀ (sigma D r) =
      (actionMul A B₀ M₀ ∘ₗ LinearMap.lTensor B₀ (rho' r)) ∘ₗ
        LinearMap.lTensor B₀ (D.c.restrictScalars A) := by
  apply TensorProduct.ext'
  intro b m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, actionMul_tmul]
  exact comp_tmul D b (sigma D r m)

theorem L4 (r : B₀ →ₗ[A] A) (hr : r 1 = 1) :
    (actionMul A B₀ M₀ ∘ₗ LinearMap.lTensor B₀ (rho' r)) ∘ₗ gmap A B₀ M₀ =
      actionMul A B₀ M₀ := by
  apply TensorProduct.ext'
  intro b m
  rw [LinearMap.comp_apply, LinearMap.comp_apply, gmap_tmul, LinearMap.lTensor_tmul, rho'_tmul,
    hr, one_smul]

theorem claim2 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) (hr : r 1 = 1) (m : M₀) :
    descentComparison D (LinearMap.lTensor B₀ (sigma D r) (D.c m)) = m := by
  have h1 : descentComparison D (LinearMap.lTensor B₀ (sigma D r) (D.c m)) =
      ((descentComparison D).restrictScalars A ∘ₗ LinearMap.lTensor B₀ (sigma D r)) (D.c m) := rfl
  rw [h1, L3, LinearMap.comp_apply]
  have h2 : LinearMap.lTensor B₀ (D.c.restrictScalars A) (D.c m) = gmap A B₀ M₀ (D.c m) :=
    D.cocycle m
  rw [h2, ← LinearMap.comp_apply, L4 r hr]
  exact D.mul_c m

theorem L5 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) (hr : r 1 = 1) :
    (LinearMap.lTensor B₀ (sigma D r) ∘ₗ D.c.restrictScalars A) ∘ₗ
      (descentComparison D).restrictScalars A = LinearMap.id := by
  apply TensorProduct.ext'
  intro b n
  have hn : D.c (n : M₀) = (1 : B₀) ⊗ₜ[A] (n : M₀) := n.2
  have hc : D.c (b • (n : M₀)) = b ⊗ₜ[A] (n : M₀) := by
    rw [map_smul, hn, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hs : sigma D r (n : M₀) = n := by
    apply Subtype.ext
    rw [sigma_val, hn, rho'_tmul, hr, one_smul]
  change LinearMap.lTensor B₀ (sigma D r) (D.c (descentComparison D (b ⊗ₜ[A] n))) = b ⊗ₜ[A] n
  rw [comp_tmul, hc, LinearMap.lTensor_tmul, hs]

theorem part4 (D : DescentDatum0Cusk A B₀ M₀) (r : B₀ →ₗ[A] A) (hr : r 1 = 1) :
    Function.Bijective (descentComparison D) := by
  constructor
  · have hleft : Function.LeftInverse
        (fun m : M₀ => LinearMap.lTensor B₀ (sigma D r) (D.c m)) (descentComparison D) := by
      intro z
      exact congrArg (fun f : B₀ ⊗[A] descendedSubmodule D →ₗ[A] B₀ ⊗[A] descendedSubmodule D =>
        f z) (L5 D r hr)
    exact hleft.injective
  · intro m
    exact ⟨_, claim2 D r hr m⟩

end descent

end OMA.P_mo_239843

/-- The unit map is the base-change map corestricted to the kernel; a linear retraction and a contracting homotopy split the complex; and for a descent datum the contraction of c by a retraction projects onto the descended submodule, giving an explicit inverse of the comparison map through the cocycle identity. -/
theorem OMA.solution : type_of% @OMA.S_mo_239843.main :=
  ⟨fun A _ B₀ B₁ _ _ _ _ B M _ _ => OMA.P_mo_239843.part1 A B₀ B₁ B M,
   fun _ _ _ _ _ _ _ _ _ hinj M _ _ _ _ h => hinj M (Subtype.ext h),
   fun A _ B₀ B₁ _ _ _ _ B r h hr hd1 hd0 => OMA.P_mo_239843.part3 A B₀ B₁ B r h hr hd1 hd0,
   fun _ _ _ _ _ _ _ _ _ _ D r hr => OMA.P_mo_239843.part4 D r hr⟩
