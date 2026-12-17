import OMAStatements.S_mo_126365
import Mathlib

namespace OMA.P_mo_126365
open OMA.S_mo_126365

lemma hT (m s : Int) (hm : m ≠ 0) : (s - s % m) / m = s / m := by
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hm]

lemma hH1 (m X Y Z : Int) (hm : m ≠ 0) : (X % m + Y + Z) / m = (X + Y + Z) / m - X / m := by
  rw [Int.emod_def, show X - m * (X / m) + Y + Z = (X + Y + Z) + (-(X / m)) * m by ring,
    Int.add_mul_ediv_right _ _ hm]
  ring

lemma hH2 (m X Y Z : Int) (hm : m ≠ 0) : (X + Y % m + Z) / m = (X + Y + Z) / m - Y / m := by
  rw [Int.emod_def, show X + (Y - m * (Y / m)) + Z = (X + Y + Z) + (-(Y / m)) * m by ring,
    Int.add_mul_ediv_right _ _ hm]
  ring

end OMA.P_mo_126365

open OMA.S_mo_126365 OMA.P_mo_126365 in
/-- β(c) = δc/m is exact; δ³δ² = 0 and lifts differ by m·(coboundary); the extension's
transgression cochain is the floor (s)/m whose coboundary telescopes to δc/m; the D₈ class
is nontrivial by a mod-2 parity certificate on three triples. -/
theorem OMA.solution : type_of% @OMA.S_mo_126365.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G mul m hassoc hm
    have hm0 : m ≠ 0 := by omega
    refine ⟨fun c hδ g₁ g₂ g₃ g₄ => ?_, fun c c' η hδ hc' => ?_⟩
    · have hβ : ∀ a b d, m * bockstein mul m c a b d = cobound2 mul c a b d :=
        fun a b d => Int.mul_ediv_cancel' (hδ a b d)
      have : m * cobound3 mul (bockstein mul m c) g₁ g₂ g₃ g₄ = 0 := by
        simp only [cobound3, mul_add, mul_sub, hβ]
        simp only [cobound2, hassoc]
        ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hm0
      · exact h
    · let e : G → G → Int := fun g₁ g₂ => (c' g₁ g₂ - c g₁ g₂ - cobound1 mul η g₁ g₂) / m
      have he : ∀ g₁ g₂, c' g₁ g₂ = c g₁ g₂ + cobound1 mul η g₁ g₂ + m * e g₁ g₂ := by
        intro g₁ g₂
        have := Int.mul_ediv_cancel' (hc' g₁ g₂)
        simp only [e]; linarith
      refine ⟨e, fun g₁ g₂ g₃ => ?_⟩
      have hd : cobound2 mul c' g₁ g₂ g₃ =
          cobound2 mul c g₁ g₂ g₃ + cobound2 mul e g₁ g₂ g₃ * m := by
        simp only [cobound2, he, cobound1, hassoc]; ring
      simp only [bockstein]
      rw [hd, Int.add_mul_ediv_right _ _ hm0]
      ring
  · intro G mul one m c hassoc hone hm hc hδ
    have hm0 : m ≠ 0 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g₁ g₂ g₃ z₁ z₂ z₃
      simp only [extMul, hassoc, Prod.mk.injEq, true_and]
      have h := hδ g₁ g₂ g₃
      apply Int.ModEq.eq
      calc (z₁ + z₂ + c g₁ g₂) % m + z₃ + c (mul g₁ g₂) g₃
          ≡ (z₁ + z₂ + c g₁ g₂) + z₃ + c (mul g₁ g₂) g₃ [ZMOD m] :=
            ((Int.mod_modEq _ m).add_right _).add_right _
        _ ≡ z₁ + (z₂ + z₃ + c g₂ g₃) + c g₁ (mul g₂ g₃) [ZMOD m] := by
            rw [Int.modEq_iff_dvd]
            convert h using 1
            simp only [cobound2]; ring
        _ ≡ z₁ + (z₂ + z₃ + c g₂ g₃) % m + c g₁ (mul g₂ g₃) [ZMOD m] :=
            (((Int.mod_modEq _ m).symm.add_left _)).add_right _
    · intro g z hz0 hzm
      simp only [extMul, (hone g).1, (hone g).2, (hc g).1, (hc g).2, zero_add, add_zero,
        Int.emod_eq_of_lt hz0 hzm]
      simp
    · intro z₁ z₂
      simp [transgrCochain, fiberFundCocycle, (hc one).1]
    · intro g₁ g₂ g₃ z₁ z₂ z₃ _ _ _ _ _ _
      obtain ⟨k, hk⟩ := hδ g₁ g₂ g₃
      simp only [cobound2, extMul, transgrCochain, hT m _ hm0, hH1 m _ _ _ hm0, hH2 m _ _ _ hm0]
      simp only [bockstein, hk, Int.mul_ediv_cancel_left _ hm0]
      have e : z₁ + (z₂ + z₃ + c g₂ g₃) + c g₁ (mul g₂ g₃) =
          (z₁ + z₂ + c g₁ g₂ + z₃ + c (mul g₁ g₂) g₃) + k * m := by
        simp only [cobound2] at hk; linarith
      rw [e, Int.add_mul_ediv_right _ _ hm0]
      ring
  · refine ⟨by decide, by decide, fun η h => ?_⟩
    have h1 := h (false, true) (true, false) (false, true)
    have h2 := h (true, false) (false, true) (true, false)
    have h3 := h (true, true) (false, true) (true, true)
    simp [bockstein, cobound2, v4Mul, d8Cocycle] at h1 h2 h3
    omega
