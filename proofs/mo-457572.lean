import OMAStatements.S_mo_457572
import Mathlib

open OMA.S_mo_457572 in
/-- CM at inert primes gives 2 a_l = 0; twist by the Jacobi symbol mod q (CM transfers with modulus D q); trivial-character form mod a large prime s for part 3. -/
theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η h2 hcm ℓ hℓ hD hη
    have := hcm ℓ hℓ hD
    rw [hη] at this
    apply h2
    push_cast at this
    linear_combination -this
  · intro R _ p N q F hp hq hq2 hqp
    have hq0 : NeZero q := ⟨hq.ne_zero⟩
    let χ : ℕ → ℤ := fun n => jacobiSym (n : ℤ) q
    have hmul : ∀ m n, χ (m * n) = χ m * χ n := by
      intro m n; simp only [χ]; push_cast; exact jacobiSym.mul_left _ _ _
    have hone : χ 1 = 1 := by simp only [χ]; push_cast; exact jacobiSym.one_left _
    have hpow : ∀ n k, χ (n ^ k) = χ n ^ k := by
      intro n k; simp only [χ]; push_cast; exact jacobiSym.pow_left _ _ _
    have hsq : ∀ n, Nat.Coprime n q → χ n ^ 2 = 1 := by
      intro n hn; simp only [χ]; apply jacobiSym.sq_one
      rw [Int.gcd_natCast_natCast]; exact hn
    have hzero : ∀ n, q ∣ n → χ n = 0 := by
      intro n hn; simp only [χ]
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      intro h
      have := Nat.Coprime.coprime_dvd_left hn h
      rw [Nat.coprime_self] at this
      exact hq.one_lt.ne' this
    have hsqR : ∀ n, Nat.Coprime n q → (χ n : R) * (χ n : R) = 1 := by
      intro n hn
      have := hsq n hn
      have : ((χ n ^ 2 : ℤ) : R) = 1 := by rw [this]; simp
      push_cast at this; rw [← this]; ring
    have hcopP : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
    let G : HidaEigenform R p (N * q) :=
      { coeff := fun n => (χ n : R) * F.coeff n
        nebentypus := fun ℓ => (χ ℓ : R) ^ 2 * F.nebentypus ℓ
        coeff_one := by simp [hone, F.coeff_one]
        coeff_mul_coprime := by
          intro m n hmn
          rw [hmul, F.coeff_mul_coprime hmn]; push_cast; ring
        hecke_prime_pow := by
          intro ℓ hℓ hdiv r
          have hdiv' : ¬ ℓ ∣ N * p := fun h => hdiv (dvd_trans h ⟨q, by ring⟩)
          rw [hpow, hpow, hpow, F.hecke_prime_pow hℓ hdiv' r]
          push_cast; ring
        p_ordinary := by
          refine IsUnit.mul ?_ F.p_ordinary
          exact ⟨⟨(χ p : R), (χ p : R), hsqR p hcopP, hsqR p hcopP⟩, rfl⟩ }
    refine ⟨G, fun n hn => by simp [G, hzero n hn], ?_⟩
    constructor
    · rintro ⟨D, η, hη, hG⟩
      let η' : ℕ → ℤ := fun n => if Nat.Coprime n q then η n else 0
      refine ⟨D * q, η', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [η', hη.1]
      · intro m n
        simp only [η', Nat.coprime_mul_iff_left]
        split_ifs <;> simp_all [hη.2.1]
      · intro n hn
        simp only [η']
        split_ifs with h
        · apply hη.2.2.1
          intro h'; exact hn (Nat.Coprime.mul_right h' h)
        · rfl
      · intro n hn
        rw [Nat.coprime_mul_iff_right] at hn
        simp only [η', if_pos hn.2]
        exact hη.2.2.2.1 n hn.1
      · intro M
        obtain ⟨ℓ, hM, hℓ, hD, hη1⟩ := hη.2.2.2.2 (M + q)
        refine ⟨ℓ, by omega, hℓ, ?_, ?_⟩
        · intro h
          rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
          · exact hD h
          · have := Nat.le_of_dvd hq.pos h; omega
        · have hc : Nat.Coprime ℓ q := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr
            (fun h => by have := Nat.le_of_dvd hq.pos h; omega)
          simp only [η', if_pos hc]; exact hη1
      · intro ℓ hℓ hDq
        have hD : ¬ ℓ ∣ D := fun h => hDq (dvd_mul_of_dvd_left h q)
        have hqℓ : ¬ ℓ ∣ q := fun h => hDq (dvd_mul_of_dvd_right h D)
        have hc : Nat.Coprime ℓ q := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr hqℓ
        have := hG ℓ hℓ hD
        simp only [G] at this
        simp only [η', if_pos hc]
        have e := hsqR ℓ hc
        calc (η ℓ : R) * F.coeff ℓ = (χ ℓ : R) * ((η ℓ : R) * ((χ ℓ : R) * F.coeff ℓ)) := by
              linear_combination (η ℓ : R) * F.coeff ℓ * e.symm
          _ = (χ ℓ : R) * ((χ ℓ : R) * F.coeff ℓ) := by rw [this]
          _ = F.coeff ℓ := by linear_combination F.coeff ℓ * e
    · rintro ⟨D, η, hη, hF⟩
      refine ⟨D, η, hη, fun ℓ hℓ hD => ?_⟩
      simp only [G]
      have := hF ℓ hℓ hD
      linear_combination (χ ℓ : R) * this
  · intro p hp
    obtain ⟨s, hs1, hs⟩ := Nat.exists_infinite_primes (p + 1)
    let G : HidaEigenform ℤ p s :=
      { coeff := fun n => if Nat.Coprime n s then 1 else 0
        nebentypus := fun _ => 0
        coeff_one := by simp
        coeff_mul_coprime := by
          intro m n _
          have e := @Nat.coprime_mul_iff_left m n s
          show (if Nat.Coprime (m * n) s then (1 : ℤ) else 0) =
            (if Nat.Coprime m s then 1 else 0) * (if Nat.Coprime n s then 1 else 0)
          by_cases h1 : Nat.Coprime m s <;> by_cases h2 : Nat.Coprime n s
          · rw [if_pos (e.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
          · rw [if_neg (fun h => h2 (e.1 h).2), if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg (fun h => h1 (e.1 h).1), if_neg h1, zero_mul]
          · rw [if_neg (fun h => h1 (e.1 h).1), if_neg h1, zero_mul]
        hecke_prime_pow := by
          intro ℓ hℓ hdiv r
          have hc : Nat.Coprime ℓ s := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr
            (fun h => hdiv (dvd_mul_of_dvd_left h p))
          simp [hc]
        p_ordinary := by
          have hc : Nat.Coprime p s := (Nat.coprime_primes hp hs).mpr (by omega)
          show IsUnit (if Nat.Coprime p s then (1 : ℤ) else 0)
          rw [if_pos hc]; exact isUnit_one }
    refine ⟨s, G, ⟨s, hs.one_lt.le, ?_⟩, ?_⟩
    · simp only [G]
      rw [if_neg]
      rw [Nat.coprime_self]; exact hs.one_lt.ne'
    · rintro ⟨D, η, hη, hcm⟩
      obtain ⟨ℓ, hM, hℓ, hD, hη1⟩ := hη.2.2.2.2 s
      have := hcm ℓ hℓ hD
      have hc : Nat.Coprime ℓ s := (Nat.Prime.coprime_iff_not_dvd hℓ).mpr
        (fun h => by have := Nat.le_of_dvd hs.pos h; omega)
      simp only [G, if_pos hc] at this
      rw [hη1] at this
      norm_num at this
