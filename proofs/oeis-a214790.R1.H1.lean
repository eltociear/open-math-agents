import OMAReductions.R_oeis_a214790_R1

-- Credit: @eltociear
-- A finite check over 11 ≤ n ≤ 300, done by kernel evaluation of the bounded statement.

theorem OMA.solution : OMA.R_oeis_a214790_R1.H1 := by
  have key : ∀ n < 301, 11 ≤ n → ¬ n.Prime → ¬ n ∣ Nat.fib (n - 7) + 8 := by decide +kernel
  intro n h1 h2 hp
  exact key n (by omega) h1 hp
