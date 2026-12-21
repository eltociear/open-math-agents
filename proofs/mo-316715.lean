import OMAStatements.S_mo_316715
import Mathlib

namespace OMA.P_mo_316715
open OMA.S_mo_316715

open Classical in
noncomputable def pts (t : ℂ) : Finset Plane :=
  (Finset.range 7).image (fun i : ℕ => Sum.inl (2*t-1, (i:ℂ)*(2*t-1) + (i:ℂ)^2))

theorem inter_eq (t : ℂ) : fixed ∩ moving t = (pts t : Set Plane) := by
  ext p
  rcases p with ⟨x, y⟩ | d
  · simp only [pts, Set.mem_inter_iff, fixed, Set.mem_ofPred_eq, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_range, Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨i, hi, hl⟩, hm⟩
      change y = (i:ℂ) * x + (i:ℂ)^2 at hl
      change x = 2*t-1 at hm
      exact ⟨i, hi, hm.symm, by rw [hl, hm]⟩
    · rintro ⟨i, hi, hx, hy⟩
      refine ⟨⟨i, hi, ?_⟩, ?_⟩
      · change y = (i:ℂ) * x + (i:ℂ)^2
        rw [← hy, hx]
      · change x = 2*t-1
        exact hx.symm
  · simp only [pts, Set.mem_inter_iff, fixed, Set.mem_ofPred_eq, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_range, reduceCtorEq, and_false, exists_false,
      iff_false, not_and]
    intro h hm
    change d = none at hm
    obtain ⟨i, _, hl⟩ := h
    change d = some (i:ℂ) at hl
    rw [hm] at hl
    exact absurd hl (by simp)

theorem card_half : (pts (1/2)).card = 7 := by
  classical
  rw [pts, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have hc : (2:ℂ)*(1/2)-1 = 0 := by norm_num
    simp only [hc, mul_zero, zero_add, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have h' : i^2 = j^2 := by exact_mod_cast h
    exact Nat.pow_left_injective two_ne_zero h'

theorem card_zero : (pts 0).card = 6 := by
  classical
  have hc : (2:ℂ)*0-1 = -1 := by norm_num
  have hr : Finset.range 7 = insert 0 (Finset.Ico 1 7) := by decide
  rw [pts, hr, Finset.image_insert, Finset.insert_eq_of_mem]
  · rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj h
      simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
      simp only [hc, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      have h' : (i:ℤ) * (-1) + (i:ℤ)^2 = (j:ℤ) * (-1) + (j:ℤ)^2 := by exact_mod_cast h
      have h2 : ((i:ℤ) - j) * ((i:ℤ) + j - 1) = 0 := by linear_combination h'
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
  · refine Finset.mem_image.mpr ⟨1, by simp, ?_⟩
    simp only [hc, Sum.inl.injEq, Prod.mk.injEq, true_and]
    push_cast
    ring

end OMA.P_mo_316715

open OMA.S_mo_316715 in
/-- Lines y = ix + i² meet pairwise at x = -(i+j), so no three meet; the moving line meets the fixed ones in 7 points at t=1/2 and 6 at t=0 (lines 0,1 meet at x=-1), and the Euler characteristic bookkeeping gives a difference of 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_316715.main := by
  refine ⟨?_, by simp, ?_, ?_⟩
  · rintro (⟨x, y⟩ | d) i j k hi hj hk
    · change y = (i:ℂ) * x + (i:ℂ)^2 at hi
      change y = (j:ℂ) * x + (j:ℂ)^2 at hj
      change y = (k:ℂ) * x + (k:ℂ)^2 at hk
      by_contra hne
      push Not at hne
      obtain ⟨hij, hik, hjk⟩ := hne
      have cij : (i:ℂ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
      have cik : (i:ℂ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hik)
      have e1 : ((i:ℂ) - j) * (x + i + j) = 0 := by linear_combination hj - hi
      have e2 : ((i:ℂ) - k) * (x + i + k) = 0 := by linear_combination hk - hi
      have f1 := (mul_eq_zero.mp e1).resolve_left cij
      have f2 := (mul_eq_zero.mp e2).resolve_left cik
      have : (j:ℂ) = k := by linear_combination f1 - f2
      exact hjk (by exact_mod_cast this)
    · change d = some (i:ℂ) at hi
      change d = some (j:ℂ) at hj
      left
      rw [hi] at hj
      exact_mod_cast Option.some_injective _ hj
  · rw [norm_div]
    norm_num
  · intro χ b hfin hmov hadd hcompl heul
    have k1 := hfin (OMA.P_mo_316715.pts (1/2))
    have k0 := hfin (OMA.P_mo_316715.pts 0)
    rw [OMA.P_mo_316715.card_half, ← OMA.P_mo_316715.inter_eq] at k1
    rw [OMA.P_mo_316715.card_zero, ← OMA.P_mo_316715.inter_eq] at k0
    have a1 := hadd (1/2)
    have a0 := hadd 0
    have c1 := hcompl (1/2)
    have c0 := hcompl 0
    have m1 := hmov (1/2)
    have m0 := hmov 0
    have e1 := heul (1/2)
    have e0 := heul 0
    have key : euler b (1/2) = euler b 0 + 1 := by push_cast at k1 k0; linarith
    refine ⟨key, fun h => ?_⟩
    have : euler b (1/2) = euler b 0 := by simp only [euler, h]
    omega
