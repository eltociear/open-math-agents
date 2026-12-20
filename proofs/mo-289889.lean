import OMAStatements.S_mo_289889
import Mathlib

open OMA.S_mo_289889 in
/-- Homogeneity and injectivity of G turn F = s·G(m) into x = s·m; for the rational form clear denominators with the product of the b_i. -/
theorem OMA.solution : type_of% @OMA.S_mo_289889.main := by
  intro n G F x hG hhom hGx
  constructor
  · constructor
    · rintro ⟨hx, t, ht, ha⟩
      choose a ha using ha
      refine ⟨a, t⁻¹, ?_, inv_pos.mpr ht, ?_⟩
      · intro hm
        apply hx
        funext i
        have := ha i
        rw [hm] at this
        simp only [Pi.zero_apply, Int.cast_zero, mul_eq_zero] at this
        rcases this with h | h
        · exact absurd h ht.ne'
        · exact h
      · have hfun : (fun j => (a j : ℝ)) = fun j => t * x j := by
          funext j; exact (ha j).symm
        rw [hfun, hhom, hGx]
        funext i
        field_simp
    · rintro ⟨m, s, hm, hs, hF⟩
      have hxe : x = fun j => s * (m j : ℝ) := by
        apply hG
        rw [hGx, hF, hhom]
      refine ⟨?_, s⁻¹, inv_pos.mpr hs, fun i => ⟨m i, ?_⟩⟩
      · intro h0
        apply hm
        funext j
        have := congrFun h0 j
        rw [hxe] at this
        simp only [Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero] at this
        rcases this with h | h
        · exact absurd h hs.ne'
        · exact h
      · rw [hxe]
        field_simp
  · constructor
    · rintro ⟨hx, t, ht, ha⟩
      refine ⟨hx, t⁻¹, inv_pos.mpr ht, fun i => ?_⟩
      obtain ⟨a, ha⟩ := ha i
      refine ⟨a, 1, one_pos, ?_⟩
      rw [← ha]
      field_simp
      simp
    · rintro ⟨hx, s, hs, h⟩
      choose a b hb h using h
      refine ⟨hx, (∏ i, (b i : ℝ)) / s, ?_, fun i => ⟨a i * ((∏ j, b j) / b i : ℕ), ?_⟩⟩
      · apply div_pos _ hs
        apply Finset.prod_pos
        intro i _
        exact_mod_cast hb i
      · have hdvd : b i ∣ ∏ j, b j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hbi : (b i : ℝ) ≠ 0 := by exact_mod_cast (hb i).ne'
        have hxi : x i = s * a i / b i := by
          rw [← h i]; field_simp
        rw [hxi, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hbi, Nat.cast_prod]
        field_simp
