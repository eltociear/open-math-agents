import OMAStatements.S_mo_468544
import Mathlib

namespace OMA.Pre468544
open OMA.S_mo_468544

theorem G_pos : 0 < a - c := by
  unfold a c
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem c_pos : 0 < c := by unfold c; norm_num

/-- At a crest (`sin 2x = 1`), energy conservation and a nonnegative normal reaction bound
`g * sin θ * x`. -/
theorem key (g θ E x : ℝ) (u : ℝ → ℝ) (hs : Real.sin (2 * x) = 1) (hc : Real.cos (2 * x) = 0)
    (hE : u x / 2 * kineticFactor x + potential g θ x = E)
    (hN : 0 ≤ normalReaction g θ u x) :
    g * Real.sin θ * x ≤
      (g * Real.cos θ / (c / (a - c) ^ 2)) / 2 * ((1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2)
        + g * (a + c) * Real.cos θ - E := by
  have hG := G_pos
  have hcp := c_pos
  have hgap : gap x = a - c := by unfold gap; rw [hs]; ring
  have hgr : grade x = 0 := hc
  have hvx : vx x = 0 := by unfold vx; rw [hgr]; simp
  have hvy : vy x = 1 := by
    unfold vy; rw [hgap, hs, mul_one]; exact div_self hG.ne'
  have hcx : cx x = x := by unfold cx; rw [hvx]; ring
  have hcy : cy x = a + c := by unfold cy; rw [hvy]; ring
  have hcx' : cx' x = 1 + c / (a - c) := by unfold cx'; rw [hvy, hgap]; ring
  have hcy' : cy' x = 0 := by unfold cy'; rw [hvx]; simp
  have hcx'' : cx'' x = 0 := by unfold cx''; rw [hvx, hgr]; simp
  have hcy'' : cy'' x = -(c / (a - c) ^ 2) := by unfold cy''; rw [hvx, hvy, hgap]; ring
  have hK : kineticFactor x = (1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2 := by
    unfold kineticFactor; rw [hcx', hcy', hgap]; ring
  have hq : 0 < c / (a - c) ^ 2 := div_pos hcp (pow_pos hG 2)
  have hK0 : 0 < (1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2 := by positivity
  unfold normalReaction at hN
  rw [hcy'', hcy', hgr, hcx''] at hN
  have hu : u x ≤ g * Real.cos θ / (c / (a - c) ^ 2) := by
    rw [le_div_iff₀ hq]; linarith
  unfold potential at hE
  rw [hK, hcx, hcy] at hE
  have := mul_le_mul_of_nonneg_right hu hK0.le
  linarith

end OMA.Pre468544

open OMA.S_mo_468544 OMA.Pre468544 in
theorem OMA.solution : type_of% @OMA.S_mo_468544.main := by
  intro g θ hg hθ ⟨x₀, E, u, h⟩
  set B : ℝ := (g * Real.cos θ / (c / (a - c) ^ 2)) / 2 *
      ((1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2) + g * (a + c) * Real.cos θ - E with hB
  have hgs : 0 < g * Real.sin θ := mul_pos hg hθ
  obtain ⟨k, hk⟩ := exists_nat_gt (max x₀ (B / (g * Real.sin θ)))
  have hk1 : x₀ < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 : B / (g * Real.sin θ) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hpi := Real.pi_gt_three
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hxk : (k : ℝ) ≤ Real.pi / 4 + k * Real.pi := by nlinarith
  obtain ⟨-, -, hE, hN⟩ := h (Real.pi / 4 + k * Real.pi) (by linarith)
  have hs : Real.sin (2 * (Real.pi / 4 + k * Real.pi)) = 1 := by
    rw [show 2 * (Real.pi / 4 + k * Real.pi) = Real.pi / 2 + k * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hc : Real.cos (2 * (Real.pi / 4 + k * Real.pi)) = 0 := by
    rw [show 2 * (Real.pi / 4 + k * Real.pi) = Real.pi / 2 + k * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hkey := key g θ E _ u hs hc hE hN
  rw [div_lt_iff₀ hgs] at hk2
  have : g * Real.sin θ * k ≤ g * Real.sin θ * (Real.pi / 4 + k * Real.pi) :=
    mul_le_mul_of_nonneg_left hxk hgs.le
  linarith
