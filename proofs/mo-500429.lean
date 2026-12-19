import OMAStatements.S_mo_500429
import Mathlib
namespace OMA.P_mo_500429
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

noncomputable def Mo (i : ℤ) : ModuleCat.{0} (ZMod 2) :=
  if i = 1 then ModuleCat.of (ZMod 2) (ZMod 2) else ModuleCat.of (ZMod 2) PUnit

theorem Mo_zero {i : ℤ} (h : i ≠ 1) : IsZero (Mo i) := by
  rw [Mo, if_neg h]
  exact ModuleCat.isZero_of_subsingleton _

theorem Mo_one : ¬ IsZero (Mo 1) := by
  intro hz
  rw [Mo, if_pos rfl] at hz
  have := ModuleCat.subsingleton_of_isZero hz
  exact zero_ne_one (Subsingleton.elim (0 : ZMod 2) 1)
end OMA.P_mo_500429

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits OMA.P_mo_500429 in
/-- Counterexample with R = ZMod 2, M = N = ZMod 2 placed in degree 1, p = q = 0: graded Hom contains the
nonzero identity in degree 1 (target degree i+q = 1), but every summand Ext(M i, N (-i)) vanishes since i and -i are never both 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500429.main) := by
  intro h
  obtain ⟨e⟩ := h (ZMod 2) Mo Mo 0 0
  have hR : Subsingleton (DirectSum {ij : ℤ × ℤ // ij.1 + ij.2 = 0}
      fun ij => Ext (Mo ij.1.1) (Mo ij.1.2) 0) := by
    constructor
    intro x y
    refine DFinsupp.ext fun ij => ?_
    have hne : ij.1.1 ≠ 1 ∨ ij.1.2 ≠ 1 := by
      have := ij.2
      omega
    apply Ext.homEquiv₀.injective
    rcases hne with h1 | h2
    · exact (Mo_zero h1).eq_of_src _ _
    · exact (Mo_zero h2).eq_of_tgt _ _
  let τ : Discrete.functor Mo ⟶ Discrete.functor (fun i => Mo (i + 0)) :=
    Discrete.natTrans (fun i => eqToHom (by simp))
  have hτ : τ = 0 := by
    apply Ext.homEquiv₀.symm.injective
    apply e.injective
    exact Subsingleton.elim _ _
  have h1 := congrArg (fun f => NatTrans.app f ⟨1⟩) hτ
  simp only [τ, Discrete.natTrans_app, NatTrans.app_zero] at h1
  apply Mo_one
  rw [IsZero.iff_id_eq_zero]
  have h2 := congrArg (fun f => f ≫ eqToHom (show Mo (1 + 0) = Mo 1 by simp)) h1
  simp only [eqToHom_refl, zero_comp] at h2
  exact h2
