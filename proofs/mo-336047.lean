import OMAStatements.S_mo_336047
import Mathlib

namespace OMA.P_mo_336047

lemma le_mul_sInf (S : Set ℝ) (hne : S.Nonempty) (k t : ℝ) (hk : 0 ≤ k)
    (h : ∀ x ∈ S, t ≤ k * x) : t ≤ k * sInf S := by
  rcases hk.eq_or_lt with hk0 | hkpos
  · obtain ⟨x, hx⟩ := hne
    have h1 := h x hx
    rw [← hk0] at h1 ⊢
    simpa using h1
  · have h1 : t / k ≤ sInf S :=
      le_csInf hne (fun x hx => by rw [div_le_iff₀' hkpos]; exact h x hx)
    rwa [div_le_iff₀' hkpos] at h1

end OMA.P_mo_336047

/-- Part 1 chains the five bounds through the extensions; part 2 bounds the infimum for f*g by N(F*G) for every pair of admissible extensions and then passes to the infimum in each factor. -/
theorem OMA.solution : type_of% @OMA.S_mo_336047.main := by
  constructor
  · intro A B _ _ N_s N_s1 N_s2 M_s M_s1 M_s2 R E₁ E₂ C C_R C₁ C₂ hC hCR hC1 hC2 hN1 hN2
      hM1 hM2 hR hE1 hE2 hMR h1 h2 hprod f g
    calc M_s (f * g) = M_s (R (E₁ f * E₂ g)) := by rw [hR, hE1, hE2]
      _ ≤ C_R * N_s (E₁ f * E₂ g) := hMR _
      _ ≤ C_R * (C * N_s1 (E₁ f) * N_s2 (E₂ g)) := mul_le_mul_of_nonneg_left (hprod _ _) hCR
      _ ≤ C_R * (C * (C₁ * M_s1 f) * (C₂ * M_s2 g)) := by
          apply mul_le_mul_of_nonneg_left _ hCR
          exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 f) hC) (h2 g) (hN2 _)
            (mul_nonneg hC (mul_nonneg hC1 (hM1 f)))
      _ = (C_R * C * C₁ * C₂) * M_s1 f * M_s2 g := by ring
  · intro X Ω A0 A1 A2 N_s N_s1 N_s2 C hC hN hN1 hN2 hmul hprod f g ⟨F0, hF0, hF0e⟩
      ⟨G0, hG0, hG0e⟩
    unfold OMA.S_mo_336047.restrictionNorm
    have hS1 : {r : ℝ | ∃ F ∈ A1, (∀ x : Ω, F x.1 = f x) ∧ r = N_s1 F}.Nonempty :=
      ⟨_, F0, hF0, hF0e, rfl⟩
    have hS2 : {r : ℝ | ∃ F ∈ A2, (∀ x : Ω, F x.1 = g x) ∧ r = N_s2 F}.Nonempty :=
      ⟨_, G0, hG0, hG0e, rfl⟩
    have h01 : ∀ x ∈ {r : ℝ | ∃ F ∈ A1, (∀ x : Ω, F x.1 = f x) ∧ r = N_s1 F}, 0 ≤ x := by
      rintro x ⟨F, -, -, rfl⟩; exact hN1 F
    have h02 : ∀ x ∈ {r : ℝ | ∃ F ∈ A2, (∀ x : Ω, F x.1 = g x) ∧ r = N_s2 F}, 0 ≤ x := by
      rintro x ⟨F, -, -, rfl⟩; exact hN2 F
    have hb1 := le_csInf hS1 h01
    have hbd : BddBelow {r : ℝ | ∃ F ∈ A0, (∀ x : Ω, F x.1 = (f * g) x) ∧ r = N_s F} :=
      ⟨0, by rintro x ⟨F, -, -, rfl⟩; exact hN F⟩
    have key : ∀ x ∈ {r : ℝ | ∃ F ∈ A1, (∀ x : Ω, F x.1 = f x) ∧ r = N_s1 F},
        ∀ y ∈ {r : ℝ | ∃ F ∈ A2, (∀ x : Ω, F x.1 = g x) ∧ r = N_s2 F},
        sInf {r : ℝ | ∃ F ∈ A0, (∀ x : Ω, F x.1 = (f * g) x) ∧ r = N_s F} ≤ C * x * y := by
      rintro x ⟨F, hF, hFe, rfl⟩ y ⟨G, hG, hGe, rfl⟩
      refine le_trans (csInf_le hbd ⟨F * G, hmul F hF G hG, ?_, rfl⟩) (hprod F hF G hG)
      intro z; simp [hFe z, hGe z]
    apply OMA.P_mo_336047.le_mul_sInf _ hS2 _ _ (mul_nonneg hC hb1)
    intro y hy
    rw [mul_right_comm]
    apply OMA.P_mo_336047.le_mul_sInf _ hS1 _ _ (mul_nonneg hC (h02 y hy))
    intro x hx
    rw [mul_right_comm]
    exact key x hx y hy
