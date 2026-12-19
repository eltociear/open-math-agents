import OMAStatements.S_mo_229315
import Mathlib
namespace OMA.P_mo_229315
open OMA.S_mo_229315 Polynomial

lemma not_flat (k : Type) [Field k] (p : Option k) :
    ¬ Module.Flat k[X] (k[X] ⧸ chartIdeal k p) := by
  intro hflat
  set c := p.getD 0
  have hmem : (X - C c : k[X]) ∈ nonZeroDivisors k[X] :=
    mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero c)
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := k[X] ⧸ chartIdeal k p) hmem
  have h1 : (X - C c : k[X]) • (1 : k[X] ⧸ chartIdeal k p) = (X - C c) • 0 := by
    rw [smul_zero]
    show Ideal.Quotient.mk _ ((X - C c) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    simp [chartIdeal, c]
  have h2 := hreg h1
  have : (1 : k[X]) ∈ chartIdeal k p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  simp [chartIdeal] at this

/-- Total degree of a divisor. -/
noncomputable def deg (k : Type) : (Option k →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))

lemma deg_principal (k : Type) [Field k] (D : Option k →₀ ℤ) (h : D ∈ principalDivisors k) :
    deg k D = 0 := by
  have : principalDivisors k ≤ LinearMap.ker (deg k) := by
    unfold principalDivisors
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [deg]
  exact this h

end OMA.P_mo_229315

open OMA.S_mo_229315 OMA.P_mo_229315 in
/-- k[X] is flat over itself; each k[X]/(X - a) has X - a acting by zero on 1 ≠ 0, so is not torsion-free,
hence not flat; thus a flat cycle is 0, and -[∞] has degree -1 so is not principal. -/
theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  refine ⟨Module.Flat.self, not_flat k, ?_⟩
  rintro ⟨D, hD, hflat⟩
  have hD0 : D = 0 := by
    ext p
    by_contra hne
    exact not_flat k p (hflat p hne)
  subst hD0
  have := deg_principal k _ hD
  simp [deg] at this
