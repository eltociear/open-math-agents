import OMAStatements.S_mo_60219
import Mathlib

namespace OMA.P_mo_60219

open OMA.S_mo_60219

lemma fin2_cases : ∀ I : Finset (Fin 2), I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = Finset.univ := by
  decide

lemma padic_one_of_lt (q m : ℕ) (hq : q.Prime) (h0 : 0 < m) (hm : m < q) :
    padicNorm q (m : ℚ) = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  rw [padicNorm.nat_eq_one_iff]
  intro hd
  exact absurd (Nat.le_of_dvd h0 hd) (by omega)

end OMA.P_mo_60219

open OMA.S_mo_60219 OMA.P_mo_60219 in
/-- Counterexample with n = 1: x = (2^a, 1 - 2^a) over S = primes ≤ 2^a has SumNorm 1 but Height ≥ 2^a, unbounded. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_60219.main) := by
  rintro ⟨C, k, δ, hC, hk, hδ, hδ1, h⟩
  obtain ⟨a0, ha0⟩ := pow_unbounded_of_one_lt (C ^ (1 / (1 - δ))) (by norm_num : (1:ℝ) < 2)
  set a := a0 + 1 with ha
  have h2a : (2:ℝ) ^ a0 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hapos : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
  set S : Finset ℕ := Finset.filter Nat.Prime (Finset.range (2 ^ a + 1)) with hS
  let x : Fin (1 + 1) → ℚ := ![(2:ℚ) ^ a, 1 - 2 ^ a]
  have hsum : ∑ i ∈ Finset.univ, x i = 1 := by
    simp [x, Fin.sum_univ_two]
  have hSP : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hnv : SumNoVanish x := by
    intro I hI
    have hne : (1:ℚ) - 2 ^ a ≠ 0 := by
      have : (2:ℚ) ≤ 2 ^ a := by exact_mod_cast hapos
      intro h; linarith
    rcases fin2_cases I with rfl | rfl | rfl | rfl
    · simp at hI
    · simp [x]
    · simpa [x] using hne
    · rw [hsum]; norm_num
  have hsu : ∀ i, IsSUnit S (x i) := by
    intro i q hq hqS
    have hqlt : 2 ^ a < q := by
      by_contra hc
      exact hqS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩)
    haveI : Fact q.Prime := ⟨hq⟩
    fin_cases i
    · have := padic_one_of_lt q (2 ^ a) hq (by omega) hqlt
      simpa [x] using this
    · have h1 := padic_one_of_lt q (2 ^ a - 1) hq (by omega) (by omega)
      have hc : ((2 ^ a - 1 : ℕ) : ℚ) = -(1 - 2 ^ a) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc, padicNorm.neg] at h1
      simpa [x] using h1
  have hN : SumNorm S x = 1 := by
    unfold SumNorm
    rw [hsum]; simp [padicNorm.one]
  have hH : (2:ℝ) ^ a ≤ Height S x := by
    unfold Height
    have h1 : (2:ℝ) ^ a ≤ Finset.univ.sup' Finset.univ_nonempty fun i => |(x i : ℝ)| := by
      refine le_trans ?_ (Finset.le_sup' (fun i => |(x i : ℝ)|) (Finset.mem_univ 0))
      simp [x]
    have h2 : (1:ℝ) ≤ ∏ p ∈ S,
        (Finset.univ.sup' Finset.univ_nonempty fun i => (padicNorm p (x i) : ℝ)) := by
      calc (1:ℝ) = ∏ p ∈ S, (1:ℝ) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod (fun _ _ => zero_le_one)
          intro p hp
          haveI : Fact p.Prime := ⟨hSP p hp⟩
          have hna := padicNorm.nonarchimedean (p := p) (q := x 0) (r := x 1)
          have h01 : x 0 + x 1 = 1 := by simp [x]
          rw [h01, padicNorm.one] at hna
          rcases le_max_iff.mp hna with h | h
          · refine le_trans ?_ (Finset.le_sup' (fun i => (padicNorm p (x i) : ℝ)) (Finset.mem_univ 0))
            exact_mod_cast h
          · refine le_trans ?_ (Finset.le_sup' (fun i => (padicNorm p (x i) : ℝ)) (Finset.mem_univ 1))
            exact_mod_cast h
    have hpos : (0:ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty fun i => |(x i : ℝ)| :=
      le_trans (by positivity) h1
    nlinarith
  have key := h S hSP 1 le_rfl x hnv hsu
  rw [hN] at key
  simp only [Nat.cast_one, Real.one_rpow] at key
  rw [Real.rpow_neg_one] at key
  have hb : C ≤ Height S x ^ (1 - δ) := by
    have hd : 0 < 1 - δ := by linarith
    have hc1 : C = (C ^ (1 / (1 - δ))) ^ (1 - δ) := by
      rw [← Real.rpow_mul hC.le]; field_simp; simp
    rw [hc1]
    apply Real.rpow_le_rpow (by positivity) _ hd.le
    linarith
  have : 1 ≤ C⁻¹ * Height S x ^ (1 - δ) := by
    rw [le_inv_mul_iff₀ hC]; linarith
  linarith
