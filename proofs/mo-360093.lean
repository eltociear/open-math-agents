import OMAStatements.S_mo_360093

namespace OMA.P_mo_360093
open OMA.S_mo_360093

/-- The scaled parabola t ↦ (c t, t²). -/
def g (c : ℝ) (t : ℝ) : ℝ × ℝ := (c * t, t ^ 2)

theorem g_contDiff (c : ℝ) : ContDiff ℝ ⊤ (g c) := by
  unfold g
  exact (contDiff_const.mul contDiff_id).prodMk (contDiff_id.pow 2)

theorem deriv_g (c : ℝ) : deriv (g c) = fun t => (c, 2 * t) := by
  funext t
  apply HasDerivAt.deriv
  have h1 : HasDerivAt (fun t : ℝ => c * t) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  exact h1.prodMk h2

theorem deriv2_g (c : ℝ) : deriv (deriv (g c)) = fun _ => ((0 : ℝ), (2 : ℝ)) := by
  rw [deriv_g]
  funext t
  apply HasDerivAt.deriv
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact (hasDerivAt_const t c).prodMk h2

theorem var_eq (s : ℝ) : variation (g 1) (fun t => (t, 0)) s = g (1 + s) := by
  funext t
  simp [variation, g]
  ring

end OMA.P_mo_360093

open OMA.S_mo_360093 OMA.P_mo_360093 in
/-- Counterexample: γ(t) = (t, t²) with Jacobi field J(t) = (t, 0); the variation is
((1+s)t, t²), whose squared curvature at t = 0 is 4/(1+s)⁴ ≠ 4 for every small s > 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360093.main) := by
  intro h
  have hJ : ContDiff ℝ ⊤ (fun t : ℝ => ((t, 0) : ℝ × ℝ)) := contDiff_id.prodMk contDiff_const
  have hdJ : deriv (fun t : ℝ => ((t, 0) : ℝ × ℝ)) = fun _ => ((1 : ℝ), (0 : ℝ)) := by
    funext t
    exact ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv
  obtain ⟨ε, hε, hall⟩ := h (g 1) (fun t => (t, 0)) (g_contDiff 1) hJ
    (fun t => by rw [deriv_g]; simp)
    ⟨0, by rw [deriv2_g]; simp⟩
    (fun t => by rw [hdJ]; simp)
  set s := min (ε / 2) (1 / 2) with hs
  have hs0 : 0 < s := by positivity
  have hsε : |s| < ε := by
    rw [abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hreg : Regular (variation (g 1) (fun t => (t, 0)) s) := by
    rw [var_eq]; intro t h0; rw [deriv_g] at h0
    have h3 := congrArg Prod.fst h0; simp at h3; linarith
  have := hall s hsε hreg 0
  rw [var_eq] at this
  simp only [curvatureSq] at this
  rw [deriv2_g, deriv2_g, deriv_g, deriv_g] at this
  norm_num at this
  have h1 : (1 : ℝ) < 1 + s := by linarith
  have h2 : (1 : ℝ) < (1 + s) ^ 4 := one_lt_pow₀ h1 (by norm_num)
  field_simp at this
  nlinarith
