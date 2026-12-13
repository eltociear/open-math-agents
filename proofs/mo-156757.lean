import OMAStatements.S_mo_156757
import Mathlib

open OMA.S_mo_156757

/-- Forward: interpolate `f + φ • (g - f)` with a cutoff `φ` of `‖f‖` that is 1 where `‖f‖ ≤ b` and 0
where `‖f‖ ≥ c`. Backward: rescale `h` by a positive factor truncating its norm to
`max δ (‖f‖ - ‖h - f‖)`, which keeps the zero set, leaves `h = f` untouched on `‖f‖ ≥ c`, and stays
within `c + δ < r` of `f`. -/
theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r hr Z
  constructor
  · rintro ⟨g, hg, hgZ, b, hb0, hbr, hbd⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (b + r) / 2 := ⟨_, rfl⟩
    have hbc : b < c := by rw [hc]; linarith
    have hcr : c < r := by rw [hc]; linarith
    have hc0 : 0 < c := by linarith
    obtain ⟨φ, hφ⟩ : ∃ φ : X → ℝ, φ = fun x => max 0 (min 1 ((c - ‖f x‖) / (c - b))) := ⟨_, rfl⟩
    have hφc : Continuous φ := by
      rw [hφ]
      exact continuous_const.max (continuous_const.min ((continuous_const.sub hf.norm).div_const _))
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => by rw [hφ]; exact le_max_left _ _
    have hφ1 : ∀ x, φ x ≤ 1 := fun x => by
      rw [hφ]; exact max_le zero_le_one (min_le_left _ _)
    have hφone : ∀ x, ‖f x‖ ≤ b → φ x = 1 := by
      intro x hx
      have h1 : 1 ≤ (c - ‖f x‖) / (c - b) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [hφ]
      show max 0 (min 1 ((c - ‖f x‖) / (c - b))) = 1
      rw [min_eq_left h1]
      exact max_eq_right zero_le_one
    have hφzero : ∀ x, c ≤ ‖f x‖ → φ x = 0 := by
      intro x hx
      have h1 : (c - ‖f x‖) / (c - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [hφ]
      show max 0 (min 1 ((c - ‖f x‖) / (c - b))) = 0
      exact max_eq_left ((min_le_right _ _).trans h1)
    refine ⟨c, hc0, hcr, fun x => f x + φ x • (g x - f x), ?_, ?_, ?_⟩
    · exact hf.add (hφc.smul (hg.sub hf))
    · intro x
      constructor
      · intro hx
        have hx' : f x + φ x • (g x - f x) = 0 := hx
        by_cases hfx : ‖f x‖ ≤ b
        · rw [hφone x hfx, one_smul] at hx'
          have e : f x + (g x - f x) = g x := by abel
          rw [e] at hx'
          exact (hgZ x).1 hx'
        · exfalso
          have hfx' := not_le.mp hfx
          have h2 : ‖φ x • (g x - f x)‖ ≤ b := by
            rw [norm_smul, Real.norm_of_nonneg (hφ0 x)]
            calc φ x * ‖g x - f x‖ ≤ 1 * b :=
                  mul_le_mul (hφ1 x) (hbd x) (norm_nonneg _) zero_le_one
              _ = b := one_mul b
          have h3 : f x = -(φ x • (g x - f x)) := eq_neg_of_add_eq_zero_left hx'
          have h4 : ‖f x‖ = ‖φ x • (g x - f x)‖ := by
            have := congrArg norm h3
            rw [norm_neg] at this
            exact this
          linarith
      · intro hx
        have hg0 := (hgZ x).2 hx
        have hfx : ‖f x‖ ≤ b := by
          have h1 := hbd x
          rw [hg0, zero_sub, norm_neg] at h1
          exact h1
        show f x + φ x • (g x - f x) = 0
        rw [hφone x hfx, one_smul, hg0]
        abel
    · intro x hx
      show f x + φ x • (g x - f x) = f x
      rw [hφzero x hx, zero_smul, add_zero]
  · rintro ⟨c, hc0, hcr, h, hh, hhZ, hhf⟩
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (r - c) / 2 := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨m, hm⟩ : ∃ m : X → ℝ, m = fun x => max δ (‖f x‖ - ‖h x - f x‖) := ⟨_, rfl⟩
    have hmc : Continuous m := by
      rw [hm]
      exact continuous_const.max (hf.norm.sub (hh.sub hf).norm)
    have hm0 : ∀ x, 0 < m x := fun x => by
      rw [hm]; exact lt_of_lt_of_le hδ0 (le_max_left _ _)
    have hden : ∀ x, 0 < max (m x) ‖h x‖ := fun x => lt_of_lt_of_le (hm0 x) (le_max_left _ _)
    obtain ⟨lam, hlam⟩ : ∃ lam : X → ℝ, lam = fun x => m x / max (m x) ‖h x‖ := ⟨_, rfl⟩
    have hlamc : Continuous lam := by
      rw [hlam]
      exact hmc.div (hmc.max hh.norm) (fun x => (hden x).ne')
    have hlam0 : ∀ x, 0 < lam x := fun x => by
      rw [hlam]; exact div_pos (hm0 x) (hden x)
    have hlam1 : ∀ x, lam x ≤ 1 := fun x => by
      rw [hlam]; exact (div_le_one (hden x)).2 (le_max_left _ _)
    have hgn : ∀ x, lam x * ‖h x‖ ≤ m x := by
      intro x
      rw [hlam]
      show m x / max (m x) ‖h x‖ * ‖h x‖ ≤ m x
      rw [div_mul_eq_mul_div, div_le_iff₀ (hden x)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hm0 x).le
    refine ⟨fun x => lam x • h x, hlamc.smul hh, ?_, c + δ, by linarith, by rw [hδ]; linarith, ?_⟩
    · intro x
      rw [← hhZ x]
      show lam x • h x = 0 ↔ h x = 0
      rw [smul_eq_zero]
      constructor
      · rintro (h1 | h1)
        · exact absurd h1 (hlam0 x).ne'
        · exact h1
      · exact fun h1 => Or.inr h1
    · intro x
      show ‖lam x • h x - f x‖ ≤ c + δ
      by_cases hx : c ≤ ‖f x‖
      · have e := hhf x hx
        have hmx : ‖h x‖ ≤ m x := by
          rw [hm]
          show ‖h x‖ ≤ max δ (‖f x‖ - ‖h x - f x‖)
          rw [e, sub_self, norm_zero, sub_zero]
          exact le_max_right _ _
        have hl : lam x = 1 := by
          rw [hlam]
          show m x / max (m x) ‖h x‖ = 1
          rw [max_eq_left hmx]
          exact div_self (hm0 x).ne'
        rw [hl, one_smul, e, sub_self, norm_zero]
        linarith
      · have hx' := not_le.mp hx
        by_cases hcase : ‖h x - f x‖ ≤ ‖f x‖
        · have e : lam x • h x - f x = lam x • (h x - f x) - (1 - lam x) • f x := by
            rw [smul_sub, sub_smul, one_smul]
            abel
          rw [e]
          calc ‖lam x • (h x - f x) - (1 - lam x) • f x‖
                ≤ ‖lam x • (h x - f x)‖ + ‖(1 - lam x) • f x‖ := norm_sub_le _ _
            _ = lam x * ‖h x - f x‖ + (1 - lam x) * ‖f x‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (hlam0 x).le,
                  Real.norm_of_nonneg (by linarith [hlam1 x])]
            _ ≤ lam x * ‖f x‖ + (1 - lam x) * ‖f x‖ :=
                add_le_add_left (mul_le_mul_of_nonneg_left hcase (hlam0 x).le) _
            _ = ‖f x‖ := by ring
            _ ≤ c + δ := by linarith
        · have hmx : m x = δ := by
            rw [hm]
            show max δ (‖f x‖ - ‖h x - f x‖) = δ
            exact max_eq_left (by linarith)
          calc ‖lam x • h x - f x‖ ≤ ‖lam x • h x‖ + ‖f x‖ := norm_sub_le _ _
            _ = lam x * ‖h x‖ + ‖f x‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hlam0 x).le]
            _ ≤ c + δ := by
                have := hgn x
                linarith
