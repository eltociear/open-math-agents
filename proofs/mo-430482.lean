import OMAStatements.S_mo_430482
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Abs

open MeasureTheory OMA.S_mo_430482 in
/-- With φ = 0 the evolution is constant in time, forcing the continuous datum min |x| 1 to be C², which fails at 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_430482.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (fun _ => 0) contDiff_const
  set f : ℝ → ℝ := fun x => min |x| 1 with hf
  have fc : Continuous f := continuous_abs.min continuous_const
  have fb : ∃ M : ℝ, ∀ x, |f x| ≤ M := ⟨1, fun x => by
    simp only [hf]
    rw [abs_of_nonneg (le_min (abs_nonneg x) zero_le_one)]
    exact min_le_right _ _⟩
  obtain ⟨u, ⟨h0, hcont, hder⟩, -⟩ := hK f fc fb
  have key : ∀ x, u (1/2) x = f x := by
    intro x
    have hc : ContinuousOn (fun s => u s x) (Set.Icc 0 (1/2)) := by
      have : ContinuousOn ((fun p : ℝ × ℝ => u p.1 p.2) ∘ (fun s => (s, x))) (Set.Icc 0 (1/2)) := by
        refine hcont.comp (Continuous.continuousOn (by fun_prop)) ?_
        intro s hs
        exact ⟨⟨hs.1, by linarith [hs.2]⟩, Set.mem_univ _⟩
      exact this
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope (fun s => u s x) (fun _ => 0)
      (by norm_num : (0:ℝ) < 1/2) hc (fun t ht => by
        have := (hder t ⟨ht.1, by linarith [ht.2]⟩).2 x
        simpa using this)
    rw [← h0 x]
    have : (u (1/2) x - u 0 x) / (1/2 - 0) = 0 := hc2.symm
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · linarith
    · norm_num at h1
  have hd : ContDiff ℝ 2 (u (1/2)) := ((hder (1/2) ⟨by norm_num, by norm_num⟩).1)
  have hfe : u (1/2) = f := funext key
  rw [hfe] at hd
  have hdf : DifferentiableAt ℝ f 0 := (hd.differentiable (by norm_num)) 0
  apply not_differentiableAt_abs_zero
  refine hdf.congr_of_eventuallyEq ?_
  have : ∀ᶠ y in nhds (0:ℝ), |y| < 1 := by
    have := (continuous_abs.tendsto (0:ℝ))
    simp only [abs_zero] at this
    exact this (Iio_mem_nhds (by norm_num))
  filter_upwards [this] with y hy
  simp only [hf]
  exact (min_eq_left hy.le).symm
