import OMAStatements.S_mo_454335
import Mathlib

namespace OMA.Sol454335

theorem sol (R : Type) [Ring R] (I : Type) [AddCommGroup I] [Module R I]
    [Module.Injective R I] (X : Submodule R I)
    (hess : ∀ N : Submodule R I, N ≠ ⊥ → N ⊓ X ≠ ⊥) :
    ((∀ (A : Submodule R X) (h : A →ₗ[R] X), ∃ f : X →ₗ[R] X, ∀ a : A, f a = h a) ↔
      ∀ φ : I →ₗ[R] I, X.map φ ≤ X) := by
  constructor
  · intro hq φ
    obtain ⟨A, hA⟩ : ∃ A : Submodule R X, A = (X.comap φ).comap X.subtype := ⟨_, rfl⟩
    have hAmem : ∀ a : X, a ∈ A ↔ φ (a : I) ∈ X := by
      intro a
      rw [hA]
      rfl
    obtain ⟨f, hf⟩ := hq A
      ((φ.comp (X.subtype.comp A.subtype)).codRestrict X (fun a => (hAmem a.1).mp a.2))
    have hfa : ∀ a : X, a ∈ A → ((f a : X) : I) = φ (a : I) := by
      intro a ha
      have h1 := hf ⟨a, ha⟩
      have h2 := congrArg (fun z : X => (z : I)) h1
      exact h2
    have key : ∀ x : X, φ (x : I) - ((f x : X) : I) = 0 := by
      intro x
      by_contra hne
      have hN : Submodule.span R {φ (x : I) - ((f x : X) : I)} ≠ ⊥ := by
        intro hbot
        apply hne
        have hmem : φ (x : I) - ((f x : X) : I) ∈ Submodule.span R {φ (x : I) - ((f x : X) : I)} :=
          Submodule.subset_span rfl
        rw [hbot] at hmem
        exact (Submodule.mem_bot R).mp hmem
      obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hess _ hN)
      obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
      -- c • (φ x - f x) ∈ X, so φ (c • x) ∈ X, so c • x ∈ A
      have hcx : φ ((c • x : X) : I) ∈ X := by
        have e : φ ((c • x : X) : I) = c • (φ (x : I) - ((f x : X) : I)) + ((f (c • x) : X) : I) := by
          rw [map_smul f c x]
          simp only [Submodule.coe_smul, map_smul, smul_sub]
          abel
        rw [e]
        exact X.add_mem hy2 (f (c • x)).2
      have h3 := hfa (c • x) ((hAmem _).mpr hcx)
      apply hy0
      have e2 : c • (φ (x : I) - ((f x : X) : I)) = φ ((c • x : X) : I) - ((f (c • x) : X) : I) := by
        rw [map_smul f c x]
        simp only [Submodule.coe_smul, map_smul, smul_sub]
      rw [e2, h3, sub_self]
    rintro _ ⟨x, hx, rfl⟩
    have h := key ⟨x, hx⟩
    have h' : φ x = ((f ⟨x, hx⟩ : X) : I) := sub_eq_zero.mp h
    rw [h']
    exact (f ⟨x, hx⟩).2
  · intro hinv A h
    have hinj : Function.Injective (X.subtype.comp A.subtype) := by
      intro a b hab
      exact Subtype.ext (Subtype.ext hab)
    obtain ⟨φ, hφ⟩ := Module.Injective.out (X.subtype.comp A.subtype) hinj (X.subtype.comp h)
    refine ⟨(φ.comp X.subtype).codRestrict X
      (fun x => hinv φ (Submodule.mem_map_of_mem x.2)), fun a => ?_⟩
    apply Subtype.ext
    exact hφ a

end OMA.Sol454335

theorem OMA.solution : type_of% @OMA.S_mo_454335.main := OMA.Sol454335.sol
