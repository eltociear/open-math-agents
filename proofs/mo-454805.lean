import OMAStatements.S_mo_454805
import Mathlib

/-- Invariance by reindexing the sum along right multiplication, Hermitian symmetry termwise, and positivity since the form at (u,u) is the sum of squared norms, whose g = 1 term is the squared norm of u. -/
theorem OMA.solution : type_of% @OMA.S_mo_454805.main := by
  intro G V _ _ _ _ ρ
  refine ⟨?_, ?_, ?_⟩
  · intro h u v
    unfold OMA.S_mo_454805.averagedForm
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight h) (fun g => inner ℂ (ρ g u) (ρ g v)))
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [map_mul]
  · intro u v
    unfold OMA.S_mo_454805.averagedForm
    rw [star_sum]
    exact Finset.sum_congr rfl fun g _ => inner_conj_symm _ _
  · intro u
    have hB : OMA.S_mo_454805.averagedForm ρ u u = ((∑ g : G, ‖ρ g u‖ ^ 2 : ℝ) : ℂ) := by
      unfold OMA.S_mo_454805.averagedForm
      push_cast
      exact Finset.sum_congr rfl fun g _ => inner_self_eq_norm_sq_to_K _
    rw [hB, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨Finset.sum_nonneg fun g _ => sq_nonneg _, rfl, ?_, ?_⟩
    · intro h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun g _ => sq_nonneg (‖ρ g u‖))).1 h0 1
        (Finset.mem_univ _)
      simpa using h1
    · rintro rfl; simp
