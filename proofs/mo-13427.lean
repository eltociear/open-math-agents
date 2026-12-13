import OMAStatements.S_mo_13427
import Mathlib

namespace OMA.P_mo_13427
open OMA.S_mo_13427

variable {A : Type} (L : FreeMonoid A → ℝ)

def Lop (x : FreeMonoid A) :
    (FreeMonoid A × FreeMonoid A → ℝ) →ₗ[ℝ] (FreeMonoid A × FreeMonoid A → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun pq => (pq.1 * x, pq.2))

def Rop (y : FreeMonoid A) :
    (FreeMonoid A × FreeMonoid A → ℝ) →ₗ[ℝ] (FreeMonoid A × FreeMonoid A → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun pq => (pq.1, y * pq.2))

lemma Lop_ctx (x y : FreeMonoid A) : Lop x (contextVec L y) = contextVec L (x * y) := by
  funext pq
  show L (pq.1 * x * y * pq.2) = L (pq.1 * (x * y) * pq.2)
  rw [mul_assoc pq.1 x y]

lemma Rop_ctx (x y : FreeMonoid A) : Rop y (contextVec L x) = contextVec L (x * y) := by
  funext pq
  show L (pq.1 * x * (y * pq.2)) = L (pq.1 * (x * y) * pq.2)
  simp only [mul_assoc]

lemma Lop_mem (x : FreeMonoid A) : ∀ v ∈ contextSpace L, Lop x v ∈ contextSpace L := by
  have h : contextSpace L ≤ (contextSpace L).comap (Lop x) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    show Lop x (contextVec L y) ∈ contextSpace L
    rw [Lop_ctx]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact h

lemma Rop_mem (y : FreeMonoid A) : ∀ v ∈ contextSpace L, Rop y v ∈ contextSpace L := by
  have h : contextSpace L ≤ (contextSpace L).comap (Rop y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    show Rop y (contextVec L x) ∈ contextSpace L
    rw [Rop_ctx]
    exact Submodule.subset_span ⟨_, rfl⟩
  exact h

def LopS (x : FreeMonoid A) : contextSpace L →ₗ[ℝ] contextSpace L :=
  (Lop x).restrict (Lop_mem L x)

def RopS (y : FreeMonoid A) : contextSpace L →ₗ[ℝ] contextSpace L :=
  (Rop y).restrict (Rop_mem L y)

lemma LopS_ctx (x y : FreeMonoid A) :
    LopS L x (contextVecMem L y) = contextVecMem L (x * y) := Subtype.ext (Lop_ctx L x y)

lemma RopS_ctx (x y : FreeMonoid A) :
    RopS L y (contextVecMem L x) = contextVecMem L (x * y) := Subtype.ext (Rop_ctx L x y)

lemma comm (x z : FreeMonoid A) (v : contextSpace L) :
    RopS L z (LopS L x v) = LopS L x (RopS L z v) := Subtype.ext (funext fun _ => rfl)

lemma LopS_one (v : contextSpace L) : LopS L 1 v = v := by
  refine Subtype.ext (funext fun pq => ?_)
  show v.1 (pq.1 * 1, pq.2) = v.1 pq
  rw [mul_one]

lemma RopS_one (v : contextSpace L) : RopS L 1 v = v := by
  refine Subtype.ext (funext fun pq => ?_)
  show v.1 (pq.1, 1 * pq.2) = v.1 pq
  rw [one_mul]

lemma hspan : Submodule.span ℝ (Set.range (contextVecMem L)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u, hu⟩ -
  refine Submodule.span_induction
    (p := fun v hv => (⟨v, hv⟩ : contextSpace L) ∈
      Submodule.span ℝ (Set.range (contextVecMem L))) ?_ ?_ ?_ ?_ hu
  · rintro v ⟨x, rfl⟩
    exact Submodule.subset_span ⟨x, rfl⟩
  · exact Submodule.zero_mem _
  · intro v w hv hw h1 h2
    exact Submodule.add_mem _ h1 h2
  · intro r v hv h1
    exact Submodule.smul_mem _ r h1

noncomputable def piS : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] contextSpace L :=
  Finsupp.linearCombination ℝ (contextVecMem L)

noncomputable def Psi : (FreeMonoid A →₀ ℝ) →ₗ[ℝ] (contextSpace L →ₗ[ℝ] contextSpace L) :=
  Finsupp.linearCombination ℝ (LopS L)

lemma Psi_ctx (a : FreeMonoid A →₀ ℝ) (y : FreeMonoid A) :
    Psi L a (contextVecMem L y) = RopS L y (piS L a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single x r =>
    simp [Psi, piS, Finsupp.linearCombination_single, LopS_ctx, RopS_ctx]

lemma Psi_eq (a b : FreeMonoid A →₀ ℝ) (h : piS L a = piS L b) : Psi L a = Psi L b := by
  apply LinearMap.ext_on (hspan L)
  rintro _ ⟨y, rfl⟩
  rw [Psi_ctx, Psi_ctx, h]

theorem exists_sec :
    ∃ σ : contextSpace L →ₗ[ℝ] (FreeMonoid A →₀ ℝ), ∀ u, piS L (σ u) = u := by
  have hsurj : LinearMap.range (piS L) = ⊤ := by
    rw [piS, Finsupp.range_linearCombination]
    exact hspan L
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (piS L) hsurj
  exact ⟨g, fun u => by
    have h1 := congrArg (fun f => f u) hg
    simpa using h1⟩

end OMA.P_mo_13427

open OMA.S_mo_13427 OMA.P_mo_13427 in
/-- Left and right translation operators preserve the span and commute; choosing a linear section of the surjection from finitely supported functions, the product u * v applies the combination of left translations representing u, which is well defined because on context vectors it equals a right translation of u; uniqueness and associativity follow by linear extension from generators. -/
theorem OMA.solution : type_of% @OMA.S_mo_13427.main := by
  intro A L
  obtain ⟨σ, hσ⟩ := exists_sec L
  obtain ⟨mul, hmul⟩ : ∃ m : contextSpace L →ₗ[ℝ] contextSpace L →ₗ[ℝ] contextSpace L,
      ∀ u v, m u v = Psi L (σ u) v := ⟨(Psi L).comp σ, fun _ _ => rfl⟩
  have mulL : ∀ x v, mul (contextVecMem L x) v = LopS L x v := by
    intro x v
    have h1 : Psi L (σ (contextVecMem L x)) = Psi L (Finsupp.single x 1) :=
      Psi_eq L _ _ (by rw [hσ]; simp [piS, Finsupp.linearCombination_single])
    rw [hmul, h1]
    simp [Psi, Finsupp.linearCombination_single]
  have mulR : ∀ u y, mul u (contextVecMem L y) = RopS L y u := by
    intro u y
    rw [hmul, Psi_ctx, hσ]
  have stepA : ∀ x v, mul (mul (contextVecMem L x) v) =
      (mul (contextVecMem L x)).comp (mul v) := by
    intro x v
    apply LinearMap.ext_on (hspan L)
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.comp_apply, mulR, mulR, mulL, mulL]
    exact comm L x z v
  refine ⟨mul, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y
    rw [mulL, LopS_ctx]
  · intro u v w
    have stepB : (mul.flip w).comp (mul.flip v) = mul.flip (mul v w) := by
      apply LinearMap.ext_on (hspan L)
      rintro _ ⟨x, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.flip_apply]
      rw [stepA x v]
      rfl
    have h1 := congrArg (fun f => f u) stepB
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply] using h1
  · intro u
    rw [mulL, LopS_one]
  · intro u
    rw [mulR, RopS_one]
  · rintro mul' ⟨h1, -, -, -⟩
    apply LinearMap.ext_on (hspan L)
    rintro _ ⟨x, rfl⟩
    apply LinearMap.ext_on (hspan L)
    rintro _ ⟨y, rfl⟩
    rw [h1, mulL, LopS_ctx]
