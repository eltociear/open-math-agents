import OMAReductions.R_oeis_a323748_R1
import Mathlib

/-!
# Lebesgue's theorem: `x ^ 2 + 1 = y ^ m`, `m ≥ 2`, forces `x = 0`

Reduce to a prime exponent `q`. For `q = 2` two consecutive squares would differ by `1`.
For `q` odd, `x` is even, so `x + i` and `x - i` are coprime in `ℤ[i]` and `x + i = w ^ q`
(every unit is a `q`-th power). Writing `w = a + b i`, `b ∣ 1` and `a` is even; up to a unit
`w` is `1 + a' i` with `a' = ± a`, and the real part of `(1 + a' i) ^ q` is `± 1`.
The binomial expansion gives `Re (1 + a' i) ^ q = 1 - C(q,2) a'^2 + (terms divisible by a higher
power of 2 than C(q,2) a'^2)`, which is impossible unless `a' = 0`, and then `x = 0`.
-/

namespace OMA.Sol_oeis_a323748_R1_H1

theorem lt_two_pow_pred (k : ℕ) (hk : 3 ≤ k) : k < 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have := Nat.lt_two_pow_self (n := j + 1)
  have e : 2 ^ (j + 3 - 1) = 2 * 2 ^ (j + 1) := by
    rw [show j + 3 - 1 = (j + 1) + 1 by omega, pow_succ]; ring
  omega

/-- The binomial terms of index `k ≥ 3` are more divisible by `2` than the term of index `2`. -/
theorem tail_dvd (n k A N m : ℕ) (hA : 2 ∣ A) (hk : 3 ≤ k)
    (hP : n.choose 2 * A ^ 2 = 2 ^ N * m) : 2 ^ (N + 1) ∣ n.choose k * A ^ k := by
  obtain ⟨B, rfl⟩ := hA
  have h1 : n.choose k * k.choose 2 = n.choose 2 * (n - 2).choose (k - 2) :=
    Nat.choose_mul (by omega)
  have h2 : k.choose 2 * 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
  have h3 : (2 * B) ^ k = (2 * B) ^ 2 * (2 ^ (k - 2) * B ^ (k - 2)) := by
    rw [← mul_pow, ← pow_add]; congr 1; omega
  have h4 : n.choose k * (2 * B) ^ k * (k * (k - 1)) =
      2 ^ (N + k - 1) * (m * (n - 2).choose (k - 2) * B ^ (k - 2)) := by
    have e : 2 ^ (N + k - 1) = 2 ^ N * 2 ^ (k - 2) * 2 := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [← h2, h3, e]
    calc n.choose k * ((2 * B) ^ 2 * (2 ^ (k - 2) * B ^ (k - 2))) * (k.choose 2 * 2)
        = (n.choose k * k.choose 2) * (2 * B) ^ 2 * (2 ^ (k - 2) * B ^ (k - 2)) * 2 := by ring
      _ = (n.choose 2 * (2 * B) ^ 2) * (n - 2).choose (k - 2) *
            (2 ^ (k - 2) * B ^ (k - 2)) * 2 := by rw [h1]; ring
      _ = _ := by rw [hP]; ring
  have hkk : k * (k - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨e, o, ho, hE⟩ := Nat.exists_eq_two_pow_mul_odd hkk
  have he : e ≤ k - 2 := by
    by_contra hcon
    have hd : 2 ^ (k - 1) ∣ k * (k - 1) := by
      rw [hE]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) o
    have hlt := lt_two_pow_pred k hk
    rcases Nat.even_or_odd k with hev | hod
    · have hc : Nat.Coprime (2 ^ (k - 1)) (k - 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.coprime_two_left, Nat.odd_iff]
        rw [Nat.even_iff] at hev
        omega
      have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_right hd)
      omega
    · have hc : Nat.Coprime (2 ^ (k - 1)) k :=
        Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hod)
      have := Nat.le_of_dvd (by omega) (hc.dvd_of_dvd_mul_left hd)
      omega
  have hd : 2 ^ (N + k - 1) ∣ n.choose k * (2 * B) ^ k * 2 ^ e := by
    have hc : Nat.Coprime (2 ^ (N + k - 1)) o :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr ho)
    apply hc.dvd_of_dvd_mul_right
    rw [mul_assoc, ← hE, h4]; exact dvd_mul_right _ _
  have e2 : 2 ^ (N + k - 1) = 2 ^ (N + k - 1 - e) * 2 ^ e := by
    rw [← pow_add]; congr 1; omega
  rw [e2] at hd
  have := Nat.dvd_of_mul_dvd_mul_right (by positivity) hd
  exact (pow_dvd_pow 2 (by omega)).trans this

/-- For `a` even and nonzero, the real part of `(1 + a i) ^ n` is never `± 1` (`n ≥ 2`). -/
theorem re_pow_ne (a : ℤ) (ha : 2 ∣ a) (ha0 : a ≠ 0) (n : ℕ) (hn : 2 ≤ n) (δ : ℤ)
    (hδ : δ = 1 ∨ δ = -1) : ((⟨1, a⟩ : GaussianInt) ^ n).re ≠ δ := by
  intro hre
  have hA : 2 ∣ a.natAbs := by omega
  have hP0 : n.choose 2 * a.natAbs ^ 2 ≠ 0 :=
    Nat.mul_ne_zero (Nat.choose_pos hn).ne' (pow_ne_zero _ (by omega))
  obtain ⟨N, m, hm, hP⟩ := Nat.exists_eq_two_pow_mul_odd hP0
  have hPz : (n.choose 2 : ℤ) * a ^ 2 = 2 ^ N * m := by
    have := congrArg (Nat.cast : ℕ → ℤ) hP
    push_cast at this
    rw [sq_abs] at this
    exact this
  have hW : ∃ W : GaussianInt, (⟨1, a⟩ : GaussianInt) ^ n =
      ((2 ^ (N + 1) : ℤ) : GaussianInt) * W + (⟨0, a⟩ : GaussianInt) ^ 2 * (n.choose 2 : ℕ)
        + ⟨0, a⟩ * (n : ℕ) + 1 := by
    have hz : (⟨1, a⟩ : GaussianInt) = ⟨0, a⟩ + 1 := by ext <;> simp
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [hz, add_pow, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hdvd : ((2 ^ (N + 1) : ℤ) : GaussianInt) ∣ ∑ i ∈ Finset.range n',
        (⟨0, a⟩ : GaussianInt) ^ (i + 1 + 1 + 1) * 1 ^ (n' + 2 - (i + 1 + 1 + 1)) *
          ((n' + 2).choose (i + 1 + 1 + 1) : ℕ) := by
      apply Finset.dvd_sum
      intro i _
      have hnat := tail_dvd (n' + 2) (i + 1 + 1 + 1) a.natAbs N m hA (by omega) hP
      have hint : (2 ^ (N + 1) : ℤ) ∣ ((n' + 2).choose (i + 1 + 1 + 1) : ℤ) * a ^ (i + 1 + 1 + 1) := by
        have : ((2 ^ (N + 1) : ℕ) : ℤ) ∣
            ((n' + 2).choose (i + 1 + 1 + 1) : ℤ) * a ^ (i + 1 + 1 + 1) := by
          rw [Int.natCast_dvd]
          simpa [Int.natAbs_mul, Int.natAbs_pow] using hnat
        simpa using this
      obtain ⟨t, ht⟩ := hint
      have hc : (⟨0, a⟩ : GaussianInt) = (a : GaussianInt) * ⟨0, 1⟩ := by ext <;> simp
      refine ⟨(t : GaussianInt) * (⟨0, 1⟩ : GaussianInt) ^ (i + 1 + 1 + 1), ?_⟩
      have ht' := congrArg (Int.cast : ℤ → GaussianInt) ht
      push_cast at ht'
      rw [hc, mul_pow, one_pow, mul_one]
      push_cast
      linear_combination (⟨0, 1⟩ : GaussianInt) ^ (i + 1 + 1 + 1) * ht'
    obtain ⟨W, hW⟩ := hdvd
    refine ⟨W, ?_⟩
    rw [hW]
    simp
  obtain ⟨W, hW⟩ := hW
  have hre2 : ∀ M : ℤ, ((M : GaussianInt) * W +
      (⟨0, a⟩ : GaussianInt) ^ 2 * ((n.choose 2 : ℕ) : GaussianInt) +
      (⟨0, a⟩ : GaussianInt) * ((n : ℕ) : GaussianInt) + 1).re =
      M * W.re - (n.choose 2 : ℤ) * a ^ 2 + 1 := by
    intro M
    simp [pow_two]
    ring
  rw [hW, hre2, hPz] at hre
  obtain ⟨r, rfl⟩ := hm
  push_cast at hre
  rcases hδ with rfl | rfl
  · have h0 : (2 : ℤ) ^ N * (2 * W.re - (2 * r + 1)) = 0 := by
      linear_combination hre
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (by positivity)
    · omega
  · have hN : 2 ≤ N := by
      obtain ⟨B, hB⟩ := hA
      have e : n.choose 2 * a.natAbs ^ 2 = 4 * (n.choose 2 * B ^ 2) := by rw [hB]; ring
      rw [e] at hP
      by_contra hlt
      have : N = 0 ∨ N = 1 := by omega
      rcases this with rfl | rfl <;> omega
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
    have h2 : (2 : ℤ) = 4 * (2 ^ N' * (2 * r + 1) - 2 * 2 ^ N' * W.re) := by
      linear_combination hre
    omega

theorem unit_pow_four (u : GaussianIntˣ) : (u : GaussianInt) ^ 4 = 1 := by
  have h1 : (u : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  obtain ⟨r, s, hrs⟩ : ∃ r s : ℤ, (u : GaussianInt) = ⟨r, s⟩ := ⟨_, _, rfl⟩
  rw [hrs] at h1 ⊢
  rw [Zsqrtd.norm_def] at h1
  simp only at h1
  have h1' : r * r + s * s = 1 := by linarith
  have hr1 : r ≤ 1 := by nlinarith [mul_self_nonneg s, mul_self_nonneg r]
  have hr2 : -1 ≤ r := by nlinarith [mul_self_nonneg s, mul_self_nonneg r]
  have hs1 : s ≤ 1 := by nlinarith [mul_self_nonneg s, mul_self_nonneg r]
  have hs2 : -1 ≤ s := by nlinarith [mul_self_nonneg s, mul_self_nonneg r]
  interval_cases r <;> interval_cases s <;> simp at h1 <;> decide

/-- The final contradiction, after normalizing `w` to `1 + a i` by a unit `v = ± i`. -/
theorem final (a x : ℤ) (h : ℕ) (hh : 1 ≤ h) (ha : 2 ∣ a) (hx : x ≠ 0) (v : GaussianInt)
    (hv : v = ⟨0, 1⟩ ∨ v = ⟨0, -1⟩)
    (E : (⟨1, a⟩ : GaussianInt) ^ (2 * h + 1) = v ^ (2 * h + 1) * ⟨x, 1⟩) : False := by
  have hv2 : v ^ 2 = -1 := by
    rcases hv with rfl | rfl <;> ext <;> simp [pow_two]
  have hvq : v ^ (2 * h + 1) = (-1) ^ h * v := by rw [pow_succ, pow_mul, hv2]
  obtain ⟨δ, hδ, hE⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
      v ^ (2 * h + 1) * (⟨x, 1⟩ : GaussianInt) = ⟨δ, -δ * x⟩ := by
    rw [hvq]
    rcases neg_one_pow_eq_or GaussianInt h with hs | hs <;> rw [hs] <;>
      rcases hv with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by ext <;> simp⟩
    · exact ⟨1, Or.inl rfl, by ext <;> simp⟩
    · exact ⟨1, Or.inl rfl, by ext <;> simp⟩
    · exact ⟨-1, Or.inr rfl, by ext <;> simp⟩
  rw [hE] at E
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : (⟨1, 0⟩ : GaussianInt) = 1 := rfl
    rw [h1, one_pow] at E
    have := congrArg Zsqrtd.im E
    simp at this
    rcases this with h | h
    · rcases hδ with rfl | rfl <;> omega
    · exact hx h
  · exact re_pow_ne a ha ha0 (2 * h + 1) (by omega) δ hδ (by rw [E])

theorem prime_case (x Y q : ℕ) (hq : q.Prime) (hx0 : x ≠ 0) (h : x ^ 2 + 1 = Y ^ q) : False := by
  rcases hq.eq_two_or_odd' with rfl | hodd
  · rcases le_or_gt Y x with hle | hgt
    · have := Nat.pow_le_pow_left hle 2
      omega
    · have := Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2
      have e : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by ring
      rw [Nat.succ_eq_add_one, e] at this
      omega
  obtain ⟨hh, rfl⟩ := hodd
  have hh1 : 1 ≤ hh := by
    rcases Nat.eq_zero_or_pos hh with rfl | hpos
    · exact absurd hq (by norm_num)
    · exact hpos
  have hxe : 2 ∣ x := by
    by_contra hx
    obtain ⟨j, rfl⟩ : ∃ j, x = 2 * j + 1 := ⟨x / 2, by omega⟩
    have e1 : (2 * j + 1) ^ 2 + 1 = 4 * (j ^ 2 + j) + 2 := by ring
    rcases Nat.even_or_odd Y with hY | hY
    · obtain ⟨t, rfl⟩ := hY
      have : (t + t) ^ (2 * hh + 1) = 4 * (t ^ 2 * (t + t) ^ (2 * hh - 1)) := by
        rw [show 2 * hh + 1 = 2 + (2 * hh - 1) by omega, pow_add]; ring
      omega
    · have := (hY.pow (n := 2 * hh + 1)); rw [Nat.odd_iff] at this; omega
  obtain ⟨j, rfl⟩ := hxe
  have hprod : (⟨((2 * j : ℕ) : ℤ), 1⟩ : GaussianInt) * ⟨((2 * j : ℕ) : ℤ), -1⟩ =
      (Y : GaussianInt) ^ (2 * hh + 1) := by
    have hc : ((Y : GaussianInt)) ^ (2 * hh + 1) = (((2 * j) ^ 2 + 1 : ℕ) : GaussianInt) := by
      rw [h]; push_cast; rfl
    rw [hc, Zsqrtd.natCast_val]
    ext <;> first | (simp; done) | (simp; ring)
  have hcop : IsCoprime (⟨((2 * j : ℕ) : ℤ), 1⟩ : GaussianInt) ⟨((2 * j : ℕ) : ℤ), -1⟩ := by
    refine ⟨⟨((2 * j : ℕ) : ℤ), -1⟩ + ⟨0, 2 * (j : ℤ) ^ 2⟩, ⟨0, -(2 * (j : ℤ) ^ 2)⟩, ?_⟩
    ext <;> simp <;> ring
  obtain ⟨d, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  obtain ⟨u, hu⟩ := hd
  have hu4 := unit_pow_four u
  have huq : ((u : GaussianInt) ^ (2 * hh + 1)) ^ (2 * hh + 1) = u := by
    rw [← pow_mul, show (2 * hh + 1) * (2 * hh + 1) = 4 * (hh ^ 2 + hh) + 1 by ring,
      pow_succ, pow_mul, hu4, one_pow, one_mul]
  have hw : (d * (u : GaussianInt) ^ (2 * hh + 1)) ^ (2 * hh + 1) =
      ⟨((2 * j : ℕ) : ℤ), 1⟩ := by
    rw [mul_pow, huq, hu]
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, d * (u : GaussianInt) ^ (2 * hh + 1) = ⟨a, b⟩ := ⟨_, _, rfl⟩
  rw [hab] at hw
  have hb : b ∣ 1 := by
    have h1 : (⟨a, b⟩ : GaussianInt) - (a : GaussianInt) ∣
        (⟨a, b⟩ : GaussianInt) ^ (2 * hh + 1) - ((a ^ (2 * hh + 1) : ℤ) : GaussianInt) := by
      rw [Int.cast_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    have h2 : (b : GaussianInt) ∣ (⟨a, b⟩ : GaussianInt) - (a : GaussianInt) :=
      ⟨⟨0, 1⟩, by ext <;> simp⟩
    have h3 := h2.trans h1
    rw [hw, Zsqrtd.intCast_dvd] at h3
    have h4 := h3.2
    rw [Zsqrtd.intCast_val] at h4
    simpa using h4
  have hb' : b = 1 ∨ b = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hb)
  have hnorm : (a * a + b * b) ^ (2 * hh + 1) = (2 * (j : ℤ)) * (2 * j) + 1 := by
    have := congrArg Zsqrtd.norm hw
    rw [show (((⟨a, b⟩ : GaussianInt)) ^ (2 * hh + 1)).norm =
      ((⟨a, b⟩ : GaussianInt)).norm ^ (2 * hh + 1) from map_pow Zsqrtd.normMonoidHom _ _] at this
    simpa [Zsqrtd.norm_def] using this
  have hae : 2 ∣ a := by
    by_contra hna
    have hev : Even (a * a + b * b) := by
      have hao : Odd a := by rw [Int.odd_iff]; omega
      rcases hb' with rfl | rfl <;> simp [parity_simps, hao]
    have hev2 : Even ((a * a + b * b) ^ (2 * hh + 1)) := hev.pow_of_ne_zero (by omega)
    rw [hnorm, show (2 * (j : ℤ)) * (2 * j) + 1 = 2 * (2 * (j * j)) + 1 by ring,
      Int.even_iff] at hev2
    omega
  have hx' : ((2 * j : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hx0
  rcases hb' with rfl | rfl
  · refine final (-a) ((2 * j : ℕ) : ℤ) hh hh1 ((dvd_neg).mpr hae) hx' ⟨0, -1⟩ (Or.inr rfl) ?_
    rw [← hw, ← mul_pow]
    congr 1
    ext <;> simp
  · refine final a ((2 * j : ℕ) : ℤ) hh hh1 hae hx' ⟨0, 1⟩ (Or.inl rfl) ?_
    rw [← hw, ← mul_pow]
    congr 1
    ext <;> simp

end OMA.Sol_oeis_a323748_R1_H1

theorem OMA.solution : OMA.R_oeis_a323748_R1.H1 := by
  intro x y m hm h
  by_contra hx0
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨k, rfl⟩ := hqm
  rw [pow_mul'] at h
  exact OMA.Sol_oeis_a323748_R1_H1.prime_case x (y ^ k) q hq hx0 h
