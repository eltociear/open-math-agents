import OMAStatements.S_mo_468034
import Mathlib

namespace OMA.P_mo_468034
open OMA.S_mo_468034

/-- Rows below `k` come from the blow-up pullback, the others from the standard basis. -/
def Nk {R : Type} [CommRing R] {d : ℕ} (u : Fin d → R) (k : ℕ) : Fin d → (Fin d → R) :=
  fun j => if j.1 < k then blowupPullback u j else stdBasis d j

lemma alt {R : Type} [CommRing R] (d : ℕ) (hd : 1 ≤ d)
    (ω : (Fin d → (Fin d → R)) → R) (u : Fin d → R) (h : IsAltMultilinear d ω) :
    ω (blowupPullback u) = (u ⟨0, by omega⟩) ^ (d - 1) * ω (stdBasis d) := by
  have hN1 : Nk u 1 = stdBasis d := by
    funext j
    by_cases hj : j.1 < 1
    · have hj0 : j.1 = 0 := by omega
      simp [Nk, blowupPullback, hj0]
    · simp [Nk, hj]
  have hNd : Nk u d = blowupPullback u := by
    funext j
    simp [Nk, j.2]
  have step : ∀ k, 1 ≤ k → k < d → ω (Nk u (k + 1)) = u ⟨0, by omega⟩ * ω (Nk u k) := by
    intro k hk1 hk
    have hk0 : k ≠ 0 := by omega
    have e : Nk u (k + 1) = updateSlot (Nk u k) ⟨k, hk⟩
        (vecAdd (vecSmul (u ⟨k, hk⟩) (stdBasis d ⟨0, by omega⟩))
          (vecSmul (u ⟨0, by omega⟩) (stdBasis d ⟨k, hk⟩))) := by
      funext j
      unfold updateSlot
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        simp [Nk, blowupPullback, hk0]
      · have hjk : j.1 ≠ k := fun h => hj (Fin.ext h)
        rw [if_neg hj]
        by_cases h1 : j.1 < k
        · have h2 : j.1 < k + 1 := by omega
          simp [Nk, h1, h2]
        · have h2 : ¬ j.1 < k + 1 := by omega
          simp [Nk, h1, h2]
    have z : ω (updateSlot (Nk u k) ⟨k, hk⟩ (stdBasis d ⟨0, by omega⟩)) = 0 := by
      apply h.2.2 _ ⟨0, by omega⟩ ⟨k, hk⟩
      · intro hh
        exact hk0 (by simpa using (congrArg Fin.val hh).symm)
      · have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨k, hk⟩ := by
          intro hh
          exact hk0 (by simpa using (congrArg Fin.val hh).symm)
        have hk' : 0 < k := by omega
        simp [updateSlot, hne, Nk, blowupPullback, hk']
    have s : updateSlot (Nk u k) ⟨k, hk⟩ (stdBasis d ⟨k, hk⟩) = Nk u k := by
      funext j
      unfold updateSlot
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        simp [Nk]
      · rw [if_neg hj]
    rw [e, h.1, h.2.1, h.2.1, z, s]
    ring
  have ind : ∀ k, 1 ≤ k → k ≤ d → ω (Nk u k) = (u ⟨0, by omega⟩) ^ (k - 1) * ω (stdBasis d) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => intro _; rw [hN1]; simp
    | succ k hk1 ih =>
      intro hkd
      rw [step k hk1 (by omega), ih (by omega)]
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]
      ring
  have := ind d hd le_rfl
  rw [hNd] at this
  exact this

end OMA.P_mo_468034

open OMA.S_mo_468034 OMA.P_mo_468034 in
/-- Valuations are additive so principal divisors form a group; the relative canonical divisor is the canonical form minus the pullback, unique since a function with no zeros off the exceptional locus has none at all; the blow-up determinant is computed row by row using alternation. -/
theorem OMA.solution : type_of% @OMA.S_mo_468034.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro PrimeX PrimeY G _ strict ordX ordY KX hStarKX KY hval hcomp hprinc hK hω'
    obtain ⟨ωY, ⟨f, hf⟩, hω⟩ := hω'
    have ord1 : ∀ D, ordY D 1 = 0 := by
      intro D
      have := hval D 1 1
      rw [mul_one] at this
      linarith
    have ordinv : ∀ D g, ordY D g⁻¹ = -ordY D g := by
      intro D g
      have := hval D g g⁻¹
      rw [mul_inv_cancel, ord1] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro u v
      refine ⟨v * u⁻¹, fun D => ?_⟩
      show (KY D + ordY D v) - (hStarKX D + ordY D u) - (KY D - hStarKX D) = ordY D (v * u⁻¹)
      rw [hval, ordinv]; ring
    · refine ⟨fun D => ωY D - hStarKX D, ?_, ⟨f, fun D => ?_⟩⟩
      · rintro D ⟨P, rfl⟩
        show ωY (strict P) - hStarKX (strict P) = 0
        rw [hω, hK]; ring
      · show ωY D - hStarKX D - (KY D - hStarKX D) = ordY D f
        have := hf D
        linarith
    · rintro E₁ E₂ s1 s2 ⟨f1, h1⟩ ⟨f2, h2⟩
      have key : ∀ D, E₁ D - E₂ D = ordY D (f1 * f2⁻¹) := by
        intro D
        have a := h1 D
        have b := h2 D
        beta_reduce at a b
        rw [hval, ordinv]; linarith
      have hz : ∀ P, ordX P (f1 * f2⁻¹) = 0 := by
        intro P
        rw [← hcomp, ← key, s1 _ ⟨P, rfl⟩, s2 _ ⟨P, rfl⟩]; ring
      funext D
      have h3 := hprinc _ hz D
      have h4 := key D
      linarith
  · intro R _ d hd ω u h
    exact alt d hd ω u h
  · intro R M N _ _ act actN η hN0 hη hg x y
    obtain ⟨h1, h2, h3⟩ := hη
    obtain ⟨g, hg⟩ := hg
    obtain ⟨r, rfl⟩ := hg x
    obtain ⟨s, rfl⟩ := hg y
    rw [h1, h2, h3, hN0, hN0]
