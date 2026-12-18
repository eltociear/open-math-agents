import OMAStatements.S_mo_412710

open scoped Matrix

namespace OMA.P_mo_412710
open OMA.S_mo_412710

lemma key {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V] {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) V) (ρ : Representation (ZMod 2) G V) (g : G) (x : V) :
    actionMatrix b ρ g *ᵥ b.equivFun x = b.equivFun (ρ g x) := by
  have : actionMatrix b ρ g = LinearMap.toMatrix b b (ρ g) := by
    ext i j; rw [LinearMap.toMatrix_apply]; rfl
  rw [this, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

lemma rho_mul {G V : Type*} [Group G] [AddCommGroup V] [Module (ZMod 2) V]
    (ρ : Representation (ZMod 2) G V) (g h : G) (x : V) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul, Module.End.mul_apply]

end OMA.P_mo_412710

open OMA.P_mo_412710
/-- The matrices of ρ form a finite table; A *ᵥ [x] = [ρ g x], so the image is the orbit and its minimum is an orbit invariant. -/
theorem OMA.solution : type_of% @OMA.S_mo_412710.main := by
  intro G V _ _ _ n b ρ
  classical
  refine ⟨⟨(Set.toFinite (Set.range (OMA.S_mo_412710.actionMatrix b ρ))).toFinset, fun A => by
    simp⟩, ?_⟩
  intro table htab
  have horb : ∀ x y, y ∈ OMA.S_mo_412710.orbitFromTable table (b.equivFun x) ↔
      ∃ g, b.equivFun (ρ g x) = y := by
    intro x y
    simp only [OMA.S_mo_412710.orbitFromTable, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨A, hA, rfl⟩)
      · exact ⟨1, by simp⟩
      · obtain ⟨g, rfl⟩ := (htab A).1 hA
        exact ⟨g, (key b ρ g x).symm⟩
    · rintro ⟨g, rfl⟩
      exact Or.inr ⟨_, (htab _).2 ⟨g, rfl⟩, key b ρ g x⟩
  have hrep : ∀ x, ∃ g, b.equivFun (ρ g x) = OMA.S_mo_412710.representative table (b.equivFun x) := by
    intro x
    apply (horb x _).1
    let _ := OMA.S_mo_412710.coordinateOrder n
    unfold OMA.S_mo_412710.representative
    exact Finset.min'_mem _ _
  refine ⟨horb, hrep, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨g1, h1⟩ := hrep x
    obtain ⟨g2, h2⟩ := hrep y
    rw [h, ← h2] at h1
    have e := b.equivFun.injective h1
    refine ⟨g2⁻¹ * g1, ?_⟩
    rw [rho_mul, e, ← rho_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  · rintro ⟨g, rfl⟩
    have hs : OMA.S_mo_412710.orbitFromTable table (b.equivFun x) =
        OMA.S_mo_412710.orbitFromTable table (b.equivFun (ρ g x)) := by
      ext z
      rw [horb, horb]
      constructor
      · rintro ⟨h, rfl⟩
        refine ⟨h * g⁻¹, ?_⟩
        rw [rho_mul, ← rho_mul ρ g⁻¹, inv_mul_cancel, map_one, Module.End.one_apply]
      · rintro ⟨h, rfl⟩
        exact ⟨h * g, by rw [rho_mul]⟩
    simp only [OMA.S_mo_412710.representative, hs]
