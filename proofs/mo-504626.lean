import OMAStatements.S_mo_504626
import Mathlib

/-- Counterexample: n = 1, f the coordinate, Z = {0}, x = 0; the fibre over a small real ε is nonempty in the ball but misses Z. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_504626.main) := by
  intro h
  obtain ⟨η, hη, H⟩ := h 1 le_rfl (fun v => v 0) {0} 0 (continuous_apply 0)
    isClosed_singleton rfl rfl 1 one_pos
  have hepos : 0 < min η 1 / 2 := by
    have : 0 < min η 1 := lt_min hη one_pos
    linarith
  have h1 : min η 1 / 2 < η := by
    have := min_le_left η 1
    linarith
  have h2 : min η 1 / 2 < 1 := by
    have := min_le_right η 1
    linarith
  generalize min η 1 / 2 = e at hepos h1 h2
  have hn : ‖(e : ℂ)‖ = e := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hepos]
  have hne : (Metric.ball (0 : Fin 1 → ℂ) 1 ∩ (fun v : Fin 1 → ℂ => v 0) ⁻¹' {(e : ℂ)}).Nonempty := by
    refine ⟨fun _ => (e : ℂ), ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_const, hn]
    exact h2
  obtain ⟨y, ⟨_, hy0⟩, hy⟩ := (H (e : ℂ) (by rw [hn]; exact hepos) (by rw [hn]; exact h1)).1 hne
  rw [Set.mem_singleton_iff] at hy0
  subst hy0
  have h0 : (0 : ℂ) = (e : ℂ) := hy
  exact hepos.ne' (by exact_mod_cast h0.symm)
