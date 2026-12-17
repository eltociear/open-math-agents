import OMAStatements.S_mo_383949
import Mathlib

/-- Product of Euler classes pulls back to zero (cup-vanishing), so Gysin exactness gives
`e₁ e₂ = c e`; sections kill the Euler class; integrality plus torsion-freeness forces `c = 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_383949.main := by
  have P1 : ∀ (R : Type) [CommRing R] (H : OMA.S_mo_383949.CohomGrading R)
      (S₁ S₂ S : Type) [CommRing S₁] [CommRing S₂] [CommRing S]
      (G₁ : OMA.S_mo_383949.GysinData H S₁) (G₂ : OMA.S_mo_383949.GysinData H S₂)
      (G : OMA.S_mo_383949.GysinData H S),
      OMA.S_mo_383949.GysinSumCover G₁ G₂ G →
      ∃ c : R, H.deg c 0 ∧ G₁.euler * G₂.euler = c * G.euler := by
    intro R _ H S₁ S₂ S _ _ _ G₁ G₂ G C
    have hdeg : H.deg (G₁.euler * G₂.euler) (2 * G.rank) := by
      have := H.deg_mul G₁.euler_deg G₂.euler_deg
      rw [C.rank_eq, mul_add]; exact this
    have hp : G.pull (G₁.euler * G₂.euler) = 0 := by
      rw [map_mul]
      apply C.cup_vanish
      · rw [C.res₁_comp, G₁.pull_euler]
      · rw [C.res₂_comp, G₂.pull_euler]
    exact G.gysin_exact _ hdeg hp
  refine ⟨P1, ?_, ?_⟩
  · intro R _ H S _ G sec hs
    have := hs G.euler
    rw [G.pull_euler, map_zero] at this
    exact this.symm
  · intro RB _ HB S₁ S₂ S _ _ _ G₁ G₂ G C hint RT _ fStar hf htor RX _ gStar
    obtain ⟨c, hc, he⟩ := P1 RB HB S₁ S₂ S G₁ G₂ G C
    obtain ⟨k, rfl⟩ := hint c hc
    have h1 : fStar (G₁.euler * G₂.euler) = (k : RT) * fStar G.euler := by
      rw [he, map_mul, map_intCast]
    rw [map_mul, ← hf] at h1
    have h2 : ((k - 1 : ℤ) : RT) * fStar G.euler = 0 := by
      push_cast; linear_combination -h1
    have hk : k = 1 := by have := htor _ h2; omega
    subst hk
    rw [← map_mul, he]; simp
