import OMAStatements.S_mo_421011
import Mathlib

namespace Pre0Mo421011
open Complex

noncomputable def ψ (k : ℝ) : ℝ := Real.exp (-k ^ 2)

noncomputable def f (x : ℝ) : ℝ := Real.pi ^ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 4)

theorem hf (x : ℝ) : (f x : ℂ) = ∫ k : ℝ, (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (x : ℂ)
  have e : ∀ k : ℝ, (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      cexp (I * x * k) * cexp (-1 * (k : ℂ) ^ 2) := by
    intro k
    unfold ψ
    rw [Complex.ofReal_exp, mul_comm]
    congr 2
    · ring
    · push_cast; ring
  simp only [e]
  rw [h]
  unfold f
  rw [Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_exp]
  have c1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have c2 : ((-x ^ 2 / 4 : ℝ) : ℂ) = -(x : ℂ) ^ 2 / (4 * 1) := by
    push_cast; ring
  rw [c1, c2, div_one]

end Pre0Mo421011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  obtain ⟨x₀, hx₀⟩ := h Pre0Mo421011.ψ Pre0Mo421011.f (fun k => Real.exp_pos _)
    (by
      have := integrable_exp_neg_mul_sq (b := 1) one_pos
      simp only [neg_mul, one_mul] at this
      exact this)
    Pre0Mo421011.hf
  have h1 := hx₀ (|x₀| + 1)
  unfold Pre0Mo421011.f at h1
  have hpi : (0 : ℝ) < Real.pi ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos Real.pi_pos _
  have h2 : Real.exp (-x₀ ^ 2 / 4) ≤ Real.exp (-(|x₀| + 1) ^ 2 / 4) :=
    le_of_mul_le_mul_left h1 hpi
  rw [Real.exp_le_exp] at h2
  have h3 : x₀ ^ 2 = |x₀| ^ 2 := (sq_abs x₀).symm
  nlinarith [abs_nonneg x₀]
