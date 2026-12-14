import OMAStatements.S_mo_366521
import Mathlib

namespace OMA.P_mo_366521

/-- A point strictly closer to `x` than the complement lies in `M`. -/
theorem mem_of_lt {E : Type} [SeminormedAddCommGroup E] (M : Set E) (x w : E) (h : dist x w < Metric.infDist x Mᶜ) : w ∈ M := by
  by_contra hw
  exact absurd (Metric.infDist_le_dist_of_mem (x := x) hw) (not_le.2 h)

end OMA.P_mo_366521

open OMA.P_mo_366521 in
/-- Any point within a·d(x)+b·d(y) of ax+by is a convex combination of points in the open balls around x and y inside M, so it lies in M. -/
theorem OMA.solution : type_of% @OMA.S_mo_366521.main := by
  intro E _ _ M hM hne
  refine ⟨hM, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  set dx := Metric.infDist x Mᶜ with hdx
  set dy := Metric.infDist y Mᶜ with hdy
  have hdx0 : 0 ≤ dx := Metric.infDist_nonneg
  have hdy0 : 0 ≤ dy := Metric.infDist_nonneg
  set r := a * dx + b * dy with hr
  have hr0 : 0 ≤ r := by positivity
  rcases hr0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact Metric.infDist_nonneg
  rw [Metric.le_infDist hne]
  intro w hw
  by_contra hlt
  rw [not_le] at hlt
  apply hw
  set z := a • x + b • y with hz
  set v := w - z with hv
  have hvn : ‖v‖ < r := by rw [hv, ← dist_eq_norm, dist_comm]; exact hlt
  have key : ∀ (p : E) (d : ℝ), p ∈ M → d = Metric.infDist p Mᶜ → 0 ≤ d → p + (d / r) • v ∈ M := by
    intro p d hp hd hd0
    rcases hd0.eq_or_lt with h0 | hdpos
    · rw [← h0]; simpa using hp
    apply mem_of_lt M p
    rw [← hd, dist_eq_norm]
    have : p - (p + (d / r) • v) = -((d / r) • v) := by abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc d / r * ‖v‖ < d / r * r := by
          apply mul_lt_mul_of_pos_left hvn (by positivity)
      _ = d := by field_simp
  have h1 := key x dx hx rfl hdx0
  have h2 := key y dy hy rfl hdy0
  have h3 := hM h1 h2 ha hb hab
  have : a • (x + (dx / r) • v) + b • (y + (dy / r) • v) = w := by
    have e : (a * (dx / r) + b * (dy / r)) = 1 := by
      calc a * (dx / r) + b * (dy / r) = (a * dx + b * dy) / r := by ring
        _ = 1 := div_self hpos.ne'
    have : a • (x + (dx / r) • v) + b • (y + (dy / r) • v) = z + (a * (dx / r) + b * (dy / r)) • v := by
      rw [hz, add_smul, mul_smul, mul_smul, smul_add, smul_add]; abel
    rw [this, e, one_smul, hv]; abel
  rwa [this] at h3
