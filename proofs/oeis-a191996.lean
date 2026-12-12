import OMAStatements.S_oeis_a191996

open OMA.S_oeis_a191996 in
/-- The defined constant omits the factor 2: it is ≤ 1, while all partial products r(n) are ≥ 9/8. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a191996.main) := by
  rintro ⟨_, hT⟩
  -- the constant is at most 1
  have hC : twinPrimeConstant ≤ 1 := by
    unfold twinPrimeConstant
    set f : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 1
      else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 with hf
    have hf01 : ∀ p, 0 ≤ f p ∧ f p ≤ 1 := by
      intro p
      simp only [hf]
      split_ifs with h
      · norm_num
      · have h3 : 3 ≤ (p : ℕ) := by
          have := p.2.two_le; omega
        have h3' : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast h3
        have hpos : 0 < 1 / (((p : ℕ) : ℝ) - 1) := by apply div_pos one_pos; linarith
        have hle : 1 / (((p : ℕ) : ℝ) - 1) ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num); linarith
        constructor <;> nlinarith
    by_cases hm : Multipliable f
    · have h : Filter.Tendsto (fun s : Finset Nat.Primes => ∏ b ∈ s, f b) Filter.atTop
          (nhds (∏' p, f p)) := hm.hasProd
      exact le_of_tendsto' h fun s =>
        Finset.prod_le_one (fun p _ => (hf01 p).1) (fun p _ => (hf01 p).2)
    · rw [tprod_eq_one_of_not_multipliable hm]
  -- odd primes grow at least like 2m+1
  have hinf := Nat.infinite_setOf_prime
  have hprime : ∀ m, (Nat.nth Nat.Prime m).Prime := fun m => Nat.nth_mem_of_infinite hinf m
  have hgrow : ∀ m, 1 ≤ m → 2 * m + 1 ≤ Nat.nth Nat.Prime m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [Nat.nth_prime_one_eq_three]
    | succ m hm ih =>
      have hlt : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
        Nat.nth_strictMono hinf (Nat.lt_succ_self m)
      have hne : Nat.nth Nat.Prime (m + 1) ≠ Nat.nth Nat.Prime m + 1 := by
        intro heq
        have hq := hprime m
        have hr := hprime (m + 1)
        have hodd : Odd (Nat.nth Nat.Prime m) := hq.odd_of_ne_two (by omega)
        have hev : Even (Nat.nth Nat.Prime (m + 1)) := by
          rw [heq]; exact hodd.add_one
        have := (Nat.Prime.even_iff hr).mp hev
        omega
      omega
  -- lower bound on the partial products
  let g : ℕ → ℚ := fun j => 1 - (1 / ((primeNth j : ℚ) - 1)) ^ 2
  have hg : ∀ n, 1 ≤ n → 0 ≤ g (n + 1) ∧ 1 - 1 / (4 * (n : ℚ) ^ 2) ≤ g (n + 1) := by
    intro n hn
    have hp : 2 * n + 1 ≤ primeNth (n + 1) := by
      simp only [primeNth, Nat.add_sub_cancel]; exact hgrow n hn
    have hp' : 2 * (n : ℚ) ≤ (primeNth (n + 1) : ℚ) - 1 := by
      have : ((2 * n + 1 : ℕ) : ℚ) ≤ (primeNth (n + 1) : ℚ) := by exact_mod_cast hp
      push_cast at this; linarith
    have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
    have h1 : 1 / ((primeNth (n + 1) : ℚ) - 1) ≤ 1 / (2 * n) :=
      one_div_le_one_div_of_le (by positivity) hp'
    have h0 : 0 ≤ 1 / ((primeNth (n + 1) : ℚ) - 1) := by
      apply div_nonneg zero_le_one; linarith
    have h2 : (1 / ((primeNth (n + 1) : ℚ) - 1)) ^ 2 ≤ (1 / (2 * n)) ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    have h3 : (1 / (2 * (n : ℚ))) ^ 2 = 1 / (4 * n ^ 2) := by field_simp; ring
    have h4 : (1 / (2 * (n : ℚ))) ^ 2 ≤ 1 / 4 := by
      rw [h3]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
    simp only [g]
    constructor <;> linarith
  have hQ : ∀ n : ℕ, 2 ≤ n → 9 / 16 + 3 / (16 * ((n : ℚ) - 1)) ≤ ∏ j ∈ Finset.Icc 2 n, g j := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have : primeNth 2 = 3 := by simp [primeNth, Nat.nth_prime_one_eq_three]
      simp [g, this]
      norm_num
    | succ n hn ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      obtain ⟨hg0, hg1⟩ := hg n (by omega)
      have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
      set m : ℚ := (n : ℚ) - 1 with hm
      have hm1 : 1 ≤ m := by linarith
      have hnm : (n : ℚ) = m + 1 := by rw [hm]; ring
      have hc : (((n + 1 : ℕ) : ℚ) - 1) = m + 1 := by push_cast; linarith
      rw [hc]
      have hQpos : 0 ≤ 9 / 16 + 3 / (16 * m) := by positivity
      have key : (9 / 16 + 3 / (16 * m)) * (1 - 1 / (4 * (m + 1) ^ 2)) - (9 / 16 + 3 / (16 * (m + 1)))
          = (3 * m + 9) / (64 * m * (m + 1) ^ 2) := by
        field_simp; ring
      have kpos : 0 ≤ (3 * m + 9) / (64 * m * (m + 1) ^ 2) := by positivity
      rw [hnm] at hg1
      calc 9 / 16 + 3 / (16 * (m + 1)) ≤ (9 / 16 + 3 / (16 * m)) * (1 - 1 / (4 * (m + 1) ^ 2)) := by
            linarith
        _ ≤ (∏ j ∈ Finset.Icc 2 n, g j) * (1 - 1 / (4 * (m + 1) ^ 2)) := by
            apply mul_le_mul_of_nonneg_right ih
            have : 1 / (4 * (m + 1) ^ 2) ≤ 1 := by
              apply div_le_one_of_le₀ <;> nlinarith
            linarith
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left hg1
            linarith
  have hL : ∀ n, (9 / 8 : ℝ) ≤ (partialProduct n : ℝ) := by
    intro n
    have : (9 / 8 : ℚ) ≤ partialProduct n := by
      unfold partialProduct
      by_cases hn : 2 ≤ n
      · have h := hQ n hn
        have h' : 0 ≤ 3 / (16 * ((n : ℚ) - 1)) := by
          have : (2 : ℚ) ≤ n := by exact_mod_cast hn
          apply div_nonneg (by norm_num); linarith
        change (9 / 8 : ℚ) ≤ 2 * ∏ j ∈ Finset.Icc 2 n, g j
        linarith
      · rw [Finset.Icc_eq_empty (by omega)]
        norm_num
    have h2 : ((9 / 8 : ℚ) : ℝ) ≤ (partialProduct n : ℝ) := Rat.cast_le.mpr this
    exact le_trans (by norm_num) h2
  have := ge_of_tendsto' hT hL
  linarith
