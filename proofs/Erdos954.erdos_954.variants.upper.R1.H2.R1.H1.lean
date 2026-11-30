import OMAReductions.R_Erdos954_erdos_954_variants_upper_R1_H2_R1

-- Credit: @eltociear
-- Given ε > 0 choose m ≥ 1 with 1 ≤ m ε. The hypothesis for m gives, for k ≥ K,
-- m r(k+1) ≤ m r(k) + k², i.e. r(k+1) ≤ r(k) + k²/m ≤ r(k) + ε k².

open Filter Erdos954 in
theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmε : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    subst this
    simp at hmε
    linarith
  obtain ⟨K, hK⟩ := h m hm1
  filter_upwards [eventually_ge_atTop K] with k hk
  have h1 := hK k hk
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have h1' : (m : ℝ) * (rosen (k + 1) : ℝ) ≤ (m : ℝ) * (rosen k : ℝ) + (k : ℝ) ^ 2 := by exact_mod_cast h1
  have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
  have : (m : ℝ) * (rosen (k + 1) : ℝ) ≤ (m : ℝ) * ((rosen k : ℝ) + ε * (k : ℝ) ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this hmR
