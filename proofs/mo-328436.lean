import OMAStatements.S_mo_328436
import Mathlib
open OMA.S_mo_328436

/-- Bilinear expansion of D·(D+K) in the intersection lattice gives every adjunction identity;
Hodge index applied to (H·D)B − (H·B)D rules out B·D = 0; the genus comparisons follow from the
difference formula D·(D+K) + 2B·D, and the explicit ℙ² and cubic-surface classes are computed. -/
theorem OMA.solution : type_of% @OMA.S_mo_328436.main := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro M _ I K_X L_S H A B D
    dsimp only
    refine ⟨?_, fun hL => ?_, fun hL hA => ?_, fun hH => ?_⟩
    · simp only [twoPaMinusTwo, map_add, LinearMap.add_apply]
      ring
    · subst hL
      simp only [twoPaMinusTwo, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
        smul_eq_mul]
      ring
    · subst hL
      have hA' : A = (2 : ℤ) • H - (2 : ℤ) • B := by rw [hA]; abel
      subst hA'
      simp only [twoPaMinusTwo, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      linarith [I.symm K_X H, I.symm K_X B, I.symm B H]
    · subst hH
      simp only [twoPaMinusTwo, map_add, LinearMap.add_apply]
      linarith [I.symm K_X B, I.symm K_X D, I.symm D B]
  · intro M _ I K_S H B D hH hHBD hB hD hBD
    subst hHBD
    have eB : I.dot (B + D) B = I.dot B B + I.dot B D := by
      simp only [map_add, LinearMap.add_apply]; rw [I.symm D B]
    have eD : I.dot (B + D) D = I.dot B D + I.dot D D := by
      simp only [map_add, LinearMap.add_apply]
    have h1 : 1 ≤ I.dot B D := by
      by_contra hc
      have h0 : I.dot B D = 0 := by omega
      set x : M := I.dot (B + D) D • B - I.dot (B + D) B • D with hx
      have hHx : I.dot (B + D) x = 0 := by
        simp only [hx, map_sub, map_zsmul, smul_eq_mul]; ring
      have hneg := hH.2 x hHx
      have hxx : I.dot x x = I.dot (B + D) D ^ 2 * I.dot B B +
          I.dot (B + D) B ^ 2 * I.dot D D - 2 * I.dot (B + D) D * I.dot (B + D) B * I.dot B D := by
        simp only [hx, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [I.symm D B]; ring
      rw [hxx, eB, eD, h0] at hneg
      rw [eB, h0] at hB
      rw [eD, h0] at hD
      simp only [add_zero, zero_add] at hB hD hneg
      nlinarith [mul_pos (mul_pos hD hD) hB, mul_pos (mul_pos hB hB) hD]
    have hdiff : twoPaMinusTwo I K_S (B + D) - twoPaMinusTwo I K_S B =
        twoPaMinusTwo I K_S D + 2 * I.dot B D := by
      simp only [twoPaMinusTwo, map_add, LinearMap.add_apply]
      linarith [I.symm K_S B, I.symm K_S D, I.symm D B]
    refine ⟨h1, fun h2 => by linarith, fun h3 h2 => ?_⟩
    rcases h3 with h3 | h3 <;> linarith
  · intro M _ I K_S L_S H A B hL hA hAL hAB hAK
    subst hL
    have hA' : A = (2 : ℤ) • H - (2 : ℤ) • B := by rw [hA]; abel
    subst hA'
    have key : 4 * (twoPaMinusTwo I K_S H - twoPaMinusTwo I K_S B) =
        I.dot ((2 : ℤ) • H - (2 : ℤ) • B) ((2 : ℤ) • H) +
          2 * I.dot ((2 : ℤ) • H - (2 : ℤ) • B) B +
          2 * I.dot ((2 : ℤ) • H - (2 : ℤ) • B) K_S := by
      simp only [twoPaMinusTwo, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      linarith [I.symm K_S H, I.symm K_S B, I.symm B H]
    linarith
  · refine ⟨⟨by decide, fun x hx => ?_⟩, rfl, by decide, by decide, by decide⟩
    change 2 * x = 0 at hx
    change x * x ≤ 0
    have : x = 0 := by omega
    subst this; decide
  · refine ⟨fun I H_S C C' d e hd hC => ?_, ?_⟩
    · dsimp only
      have hC' : C' = e • H_S - C := by rw [← hC]; abel
      subst hC'
      refine ⟨?_, ?_⟩
      · simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          I.symm C H_S, hd]
        ring
      · simp only [twoPaMinusTwo, map_sub, map_add, map_zsmul, LinearMap.sub_apply,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, I.symm C H_S, hd]
        ring
    · refine ⟨![3, -1, -1, -1, -1, -1, -1], ![0, 1, 1, 0, 0, 0, 0], ![6, -3, -3, -2, -2, -2, -2],
        by decide, by decide, by decide, by decide, by decide, by decide⟩
