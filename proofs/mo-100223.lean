import OMAStatements.S_mo_100223
import Mathlib

namespace OMA.Sol100223

open OMA.S_mo_100223

theorem sol : ¬ ∃ q : Seminorm ℝ V,
    (∃ (K : ℕ) (C : ℝ), ∀ (f : V) (M : ℝ),
        (∀ j ≤ K, ∀ t : ℝ, |iteratedDeriv j (f : ℝ → ℝ) t| ≤ M) → q f ≤ C * M) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ (f : V) (t : ℝ), |iteratedDeriv k (f : ℝ → ℝ) t| ≤ C * q f) := by
  rintro ⟨q, ⟨K, C, hC⟩, h2⟩
  obtain ⟨C', hC'⟩ := h2 (2 * K + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (|C'| * |C|)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.pi * ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcn : (n : ℝ) + 1 ≤ c := by rw [hc]; nlinarith
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  have hmem : (fun t : ℝ => Real.sin (c * t)) ∈ V := by
    refine ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), ?_⟩
    intro t
    change Real.sin (c * (t + 1)) = Real.sin (c * t)
    have e : c * (t + 1) = c * t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [hc]; push_cast; ring
    rw [e, Real.sin_add_nat_mul_two_pi]
  have hder : ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun x : ℝ => Real.sin (c * x)) t =
      c ^ j * iteratedDeriv j Real.sin (c * t) := by
    intro j t
    exact congrFun (iteratedDeriv_comp_const_mul Real.contDiff_sin c) t
  have hq : q ⟨_, hmem⟩ ≤ C * c ^ K := by
    apply hC
    intro j hj t
    change |iteratedDeriv j (fun x : ℝ => Real.sin (c * x)) t| ≤ c ^ K
    rw [hder, abs_mul, abs_pow, abs_of_pos hc0]
    calc c ^ j * |iteratedDeriv j Real.sin (c * t)| ≤ c ^ j * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_sin_le_one j _) (by positivity)
      _ = c ^ j := mul_one _
      _ ≤ c ^ K := pow_le_pow_right₀ hc1 hj
  have h0 := hC' ⟨_, hmem⟩ 0
  change |iteratedDeriv (2 * K + 1) (fun x : ℝ => Real.sin (c * x)) 0| ≤ _ at h0
  have hval : |iteratedDeriv (2 * K + 1) Real.sin (c * 0)| = 1 := by
    rw [Real.iteratedDeriv_odd_sin]
    simp
  rw [hder, abs_mul, abs_pow, abs_of_pos hc0, hval, mul_one] at h0
  have hq0 : 0 ≤ q ⟨_, hmem⟩ := apply_nonneg q _
  have hcK : (0 : ℝ) < c ^ K := by positivity
  have h1 : c ^ (2 * K + 1) ≤ |C'| * |C| * c ^ K := by
    calc c ^ (2 * K + 1) ≤ C' * q ⟨_, hmem⟩ := h0
      _ ≤ |C'| * q ⟨_, hmem⟩ := mul_le_mul_of_nonneg_right (le_abs_self _) hq0
      _ ≤ |C'| * (C * c ^ K) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ ≤ |C'| * (|C| * c ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hcK.le)
            (abs_nonneg _)
      _ = |C'| * |C| * c ^ K := by ring
  have h2' : c ^ (2 * K + 1) = c ^ (K + 1) * c ^ K := by rw [← pow_add]; congr 1; omega
  rw [h2'] at h1
  have h3 : c ^ (K + 1) ≤ |C'| * |C| := le_of_mul_le_mul_right h1 hcK
  have h4 : c ≤ c ^ (K + 1) := le_self_pow₀ hc1 (Nat.succ_ne_zero K)
  linarith

end OMA.Sol100223

theorem OMA.solution : type_of% @OMA.S_mo_100223.main := OMA.Sol100223.sol
