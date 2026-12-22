import OMAStatements.S_mo_382931
import Mathlib
open OMA.S_mo_382931

/-! The function is a cubic on `[1, ∞)` and linear on `(-∞, 1]`; the one-sided pieces glue
with matching derivatives at `1`. The second derivative is `max (x - 1) 0`, which is not
differentiable at `1` because `|s| = 2 * max s 0 - s` is not differentiable at `0`. -/

namespace MO382931

theorem piece (F A B a b : ℝ → ℝ) (hA : ∀ x, HasDerivAt A (a x) x)
    (hB : ∀ x, HasDerivAt B (b x) x) (hFA : ∀ t, t ≤ 1 → F t = A t)
    (hFB : ∀ t, 1 ≤ t → F t = B t) (hab : a 1 = b 1) (x : ℝ) :
    HasDerivAt F (if x ≤ 1 then a x else b x) x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [if_pos h.le]
    apply (hA x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht using hFA t (le_of_lt ht)
  · rw [if_pos le_rfl]
    have h1 : HasDerivWithinAt F (a 1) (Set.Iic 1) 1 :=
      (hA 1).hasDerivWithinAt.congr (fun t ht => hFA t ht) (hFA 1 le_rfl)
    have h2 : HasDerivWithinAt F (a 1) (Set.Ici 1) 1 := by
      rw [hab]
      exact (hB 1).hasDerivWithinAt.congr (fun t ht => hFB t ht) (hFB 1 le_rfl)
    have h3 := h1.union h2
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · rw [if_neg (not_le.mpr h)]
    apply (hB x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht using hFB t (le_of_lt ht)

theorem d1 (x : ℝ) : HasDerivAt modelSol ((max (x - 1) 0) ^ 2 / 2 - 1 / 12) x := by
  have h := piece modelSol (fun t => -(1 / 12) * t) (fun t => (t - 1) ^ 3 / 6 - t / 12)
    (fun _ => -(1 / 12) * 1) (fun t => (t - 1) ^ 2 / 2 - 1 / 12)
    (fun x => (hasDerivAt_id' x).const_mul _)
    (fun x => by
      have h := ((((hasDerivAt_id' x).sub_const 1).pow 3).div_const 6).sub
        ((hasDerivAt_id' x).div_const 12)
      exact h.congr_deriv (by norm_num; ring))
    (fun t ht => by unfold modelSol; rw [max_eq_right (by linarith : t - 1 ≤ 0)]; ring)
    (fun t ht => by unfold modelSol; rw [max_eq_left (by linarith : (0:ℝ) ≤ t - 1)])
    (by norm_num) x
  refine h.congr_deriv ?_
  split_ifs with hx
  · rw [max_eq_right (by linarith : x - 1 ≤ 0)]; ring
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ x - 1)]

theorem d2 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12) (max (x - 1) 0) x := by
  have h := piece (fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12) (fun _ => -(1 / 12))
    (fun t => (t - 1) ^ 2 / 2 - 1 / 12) (fun _ => 0) (fun t => t - 1)
    (fun x => by simpa using hasDerivAt_const x (-(1 / 12 : ℝ)))
    (fun x => by
      have h := ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2).sub_const (1 / 12 : ℝ)
      exact h.congr_deriv (by norm_num))
    (fun t ht => by simp [max_eq_right (by linarith : t - 1 ≤ 0)])
    (fun t ht => by simp [max_eq_left (by linarith : (0:ℝ) ≤ t - 1)])
    (by norm_num) x
  refine h.congr_deriv ?_
  split_ifs with hx
  · rw [max_eq_right (by linarith : x - 1 ≤ 0)]
  · rw [max_eq_left (by linarith : (0:ℝ) ≤ x - 1)]

theorem dd : deriv (deriv modelSol) = fun x => max (x - 1) 0 := by
  have e : deriv modelSol = fun t : ℝ => (max (t - 1) 0) ^ 2 / 2 - 1 / 12 := by
    funext t; exact (d1 t).deriv
  rw [e]; funext x; exact (d2 x).deriv

theorem nd : ¬ DifferentiableAt ℝ (fun x : ℝ => max (x - 1) 0) 1 := by
  intro hg
  apply not_differentiableAt_abs_zero
  have hg' : DifferentiableAt ℝ (fun x : ℝ => max (x - 1) 0) ((fun s : ℝ => s + 1) 0) := by
    simpa using hg
  have hc := hg'.comp (0 : ℝ) (differentiableAt_id.add_const (1 : ℝ))
  have e : (abs : ℝ → ℝ) = fun s => 2 * ((fun x : ℝ => max (x - 1) 0) ∘ fun s => s + 1) s - s := by
    funext s
    simp only [Function.comp_apply, add_sub_cancel_right]
    rcases le_total s 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [e]
  exact (hc.const_mul 2).sub differentiableAt_id

end MO382931

theorem OMA.solution : type_of% @OMA.S_mo_382931.main := by
  refine ⟨by norm_num [modelSol], by norm_num [modelSol], MO382931.d1, MO382931.d2, ?_, ?_⟩
  · intro x; rw [MO382931.dd]; ring
  · rw [MO382931.dd]; exact MO382931.nd
