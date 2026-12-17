import OMAStatements.S_mo_345220
import Mathlib

namespace OMA.P_mo_345220
open OMA.S_mo_345220 Polynomial

theorem inv_iff (k : Type) [Field k] (A : Type) [CommRing A] [Algebra (Polynomial k) A] (a c : A) :
    IsInvariantLine k A a c ↔
      (a + algebraMap (Polynomial k) A X) * a = 0 ∧ (a + algebraMap (Polynomial k) A X) * c = 0 ∧
      a + algebraMap (Polynomial k) A X * c = 0 := by
  unfold IsInvariantLine xOp yOp
  constructor
  · rintro ⟨⟨l, hl⟩, ⟨m, hm⟩⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one] at hl hm
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h4, h5, h6⟩ := hm
    refine ⟨?_, ?_, ?_⟩
    · rw [h2]; exact h1.symm
    · rw [h2]; exact h3.symm
    · rw [h6, ← h5, zero_mul]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨a + algebraMap (Polynomial k) A X, ?_⟩, ⟨0, ?_⟩⟩
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one]
      exact ⟨h1.symm, trivial, h2.symm⟩
    · simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one, zero_mul]
      exact ⟨trivial, trivial, h3⟩

noncomputable abbrev gen (k : Type) [Field k] : Polynomial (Polynomial k) :=
  C (X : Polynomial k) * X * (1 - X)

abbrev Bring (k : Type) [Field k] : Type :=
  Polynomial (Polynomial k) ⧸ Ideal.span {gen k}

noncomputable instance bringRing (k : Type) [Field k] : CommRing (Bring k) :=
  Ideal.Quotient.commRing _

noncomputable instance bringAlg (k : Type) [Field k] : Algebra (Polynomial k) (Bring k) :=
  Ideal.Quotient.algebra _

noncomputable abbrev cB (k : Type) [Field k] : Bring k :=
  Ideal.Quotient.mk (Ideal.span {gen k}) (X : Polynomial (Polynomial k))

theorem tB (k : Type) [Field k] :
    algebraMap (Polynomial k) (Bring k) X =
      Ideal.Quotient.mk (Ideal.span {gen k}) (C (X : Polynomial k)) := rfl

theorem hB (k : Type) [Field k] :
    algebraMap (Polynomial k) (Bring k) X * cB k * (1 - cB k) = 0 := by
  rw [tB, cB, ← map_one (Ideal.Quotient.mk _), ← map_sub, ← map_mul, ← map_mul,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem notflat (k : Type) [Field k] : ¬ Module.Flat (Polynomial k) (Bring k) := by
  intro hf
  have hreg : IsRegular (X : Polynomial k) := IsRegular.of_ne_zero X_ne_zero
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := Bring k) hreg
  have h0 : (X : Polynomial k) • (cB k * (1 - cB k)) = (X : Polynomial k) • (0 : Bring k) := by
    rw [smul_zero]
    exact (Algebra.smul_def _ _).trans (by rw [← mul_assoc (algebraMap (Polynomial k) (Bring k) X)]; exact hB k)
  have h1 := hs h0
  let φ0 : Polynomial (Polynomial k) →+* Polynomial k :=
    eval₂RingHom (C.comp (evalRingHom 0)) X
  have hφ : ∀ x ∈ Ideal.span {gen k}, φ0 x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, rfl⟩ := hx
    simp [φ0, gen]
  let φ := Ideal.Quotient.lift _ φ0 hφ
  have := congrArg φ h1
  simp only [map_mul, map_sub, map_one, map_zero, φ, cB, Ideal.Quotient.lift_mk, φ0,
    coe_eval₂RingHom, eval₂_X] at this
  have hne : (1 - X : Polynomial k) ≠ 0 := by
    intro h; have := congrArg (eval 0) h; simp at this
  exact mul_ne_zero X_ne_zero hne this

end OMA.P_mo_345220

open OMA.S_mo_345220 OMA.P_mo_345220 Polynomial in
/-- The chart is represented by k[t][c]/(t c (1-c)) with a = -t c; t kills the nonzero class c(1-c), so it is not flat; the fibers are solved directly. -/
theorem OMA.solution : type_of% @OMA.S_mo_345220.main := by
  intro k _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [xOp, yOp, Algebra.algebraMap_self, RingHom.id_apply, Prod.smul_mk, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    simp
  · let c0 : Bring k := cB k
    let t : Bring k := algebraMap (Polynomial k) (Bring k) X
    refine ⟨Bring k, inferInstance, inferInstance, (-(t * c0), c0), ?_, ?_, notflat k⟩
    · rw [inv_iff]
      have h := hB k
      refine ⟨?_, ?_, ?_⟩
      · linear_combination (-t) * h
      · linear_combination h
      · ring
    · intro A _ _ a c hac
      obtain ⟨h1, h2, h3⟩ := (inv_iff k A a c).1 hac
      set s := algebraMap (Polynomial k) A X with hs
      have hA : s * c * (1 - c) = 0 := by linear_combination h2 - c * h3
      have hφ : ∀ x ∈ Ideal.span {gen k}, aeval c x = 0 := by
        intro x hx
        rw [Ideal.mem_span_singleton] at hx
        obtain ⟨q, rfl⟩ := hx
        simp only [gen, map_mul, map_sub, map_one, aeval_C, aeval_X]
        rw [← hs, hA, zero_mul]
      let f : Bring k →ₐ[Polynomial k] A := Ideal.Quotient.liftₐ _ (aeval c) hφ
      have fc : f c0 = c := by
        show Ideal.Quotient.liftₐ _ (aeval c) hφ
          (Ideal.Quotient.mkₐ (Polynomial k) (Ideal.span {gen k}) X) = c
        rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, aeval_X]
      have ft : f t = s := f.commutes X
      refine ⟨f, ⟨?_, fc⟩, ?_⟩
      · show f (-(t * c0)) = a
        rw [map_neg, map_mul, fc, ft]; linear_combination -h3
      · rintro g ⟨-, hg⟩
        apply Ideal.Quotient.algHom_ext
        apply Polynomial.algHom_ext
        show g c0 = f c0
        rw [fc]; exact hg
  · intro t
    let _ : Algebra (Polynomial k) k := (Polynomial.aeval t).toAlgebra
    have ht : algebraMap (Polynomial k) k X = t := by
      show (Polynomial.aeval t) X = t
      simp
    refine ⟨fun h0 c => ?_, fun hne a c => ?_⟩
    · rw [inv_iff, ht, h0]; simp
    · rw [inv_iff, ht]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have ha : a = -(t * c) := by linear_combination h3
        subst ha
        have : t * (c * (1 - c)) = 0 := by linear_combination h2
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hne
        rcases mul_eq_zero.1 h with h | h
        · left; subst h; simp
        · right; have hc : c = 1 := by linear_combination -h
          subst hc; simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simp
        · refine ⟨by ring, by ring, by ring⟩
