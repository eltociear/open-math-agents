import OMAStatements.S_oeis_a363875
import Mathlib

namespace OMA.SolA363875

open OMA.S_oeis_a363875

theorem s_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    aliquotSum (p * q) = 1 + p + q := by
  have h1 : ∑ d ∈ (p * q).divisors, d = (∑ d ∈ p.divisors, d) * ∑ d ∈ q.divisors, d :=
    Nat.Coprime.sum_divisors_mul ((Nat.coprime_primes hp hq).mpr hne)
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hp.divisors, hq.divisors,
    Finset.sum_pair hp.one_lt.ne, Finset.sum_pair hq.one_lt.ne] at h1
  have h2 : (1 + p) * (1 + q) = 1 + p + q + p * q := by ring
  unfold aliquotSum
  omega

theorem preimage (hG : StrongGoldbach) (m : ℕ) (hodd : Odd m) (h7 : 7 < m) :
    ∃ m' : ℕ, Odd m' ∧ m < m' ∧ aliquotSum m' = m := by
  obtain ⟨r, hr⟩ := hodd
  obtain ⟨p, q, hp, hq, hne, hpq⟩ := hG (m - 1) ⟨r, by omega⟩ (by omega)
  have hpodd : Odd p := by
    rcases hp.eq_two_or_odd' with h | h
    · exfalso
      rcases hq.eq_two_or_odd' with h' | h'
      · exact hne (h.trans h'.symm)
      · obtain ⟨u, hu⟩ := h'
        omega
    · exact h
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · exfalso
      obtain ⟨u, hu⟩ := hpodd
      omega
    · exact h
  have hp3 : 3 ≤ p := by
    obtain ⟨u, hu⟩ := hpodd
    have := hp.two_le
    omega
  have hq3 : 3 ≤ q := by
    obtain ⟨u, hu⟩ := hqodd
    have := hq.two_le
    omega
  refine ⟨p * q, hpodd.mul hqodd, ?_, ?_⟩
  · have a1 : 3 * q ≤ p * q := Nat.mul_le_mul hp3 (le_refl q)
    have a2 : p * 3 ≤ p * q := Nat.mul_le_mul (le_refl p) hq3
    omega
  · rw [s_pq p q hp hq hne]
    omega

theorem inf_of_big (hG : StrongGoldbach) (k m0 : ℕ) (hodd : Odd m0) (h7 : 7 < m0) (t : ℕ)
    (ht : aliquotSum^[t] m0 = k) :
    {m : ℕ | Odd m ∧ ∃ t : ℕ, aliquotSum^[t] m = k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  have key : ∀ a : ℕ, ∃ b : ℕ, (Odd b ∧ ∃ t : ℕ, aliquotSum^[t] b = k) ∧ a < b ∧ 7 < b := by
    intro a
    induction a with
    | zero => exact ⟨m0, ⟨hodd, t, ht⟩, by omega, h7⟩
    | succ a ih =>
      obtain ⟨b, ⟨hb, tb, htb⟩, hab, hb7⟩ := ih
      obtain ⟨b', hb', hlt, hs⟩ := preimage hG b hb hb7
      refine ⟨b', ⟨hb', tb + 1, ?_⟩, by omega, by omega⟩
      rw [Function.iterate_succ_apply, hs, htb]
  intro a
  obtain ⟨b, hb, hab, -⟩ := key a
  exact ⟨b, hb, hab⟩

theorem small_ne_five : ∀ n : ℕ, n < 17 → aliquotSum n ≠ 5 := by
  decide

theorem untouchable_five (n : ℕ) : aliquotSum n ≠ 5 := by
  by_cases hn : n < 17
  · exact small_ne_five n hn
  · intro h5
    by_cases hprime : n.Prime
    · unfold aliquotSum at h5
      rw [hprime.properDivisors, Finset.sum_singleton] at h5
      omega
    · have hpos : 0 < n := by omega
      have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hle : n.minFac ≤ n / n.minFac := Nat.minFac_le_div hpos hprime
      have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      obtain ⟨d, hd⟩ : ∃ d, d = n / n.minFac := ⟨_, rfl⟩
      rw [← hd] at hle hmul
      have hdn : d < n := by
        have : 2 * d ≤ n.minFac * d := Nat.mul_le_mul hp2 (le_refl d)
        omega
      have hsub : ({1, d} : Finset ℕ) ⊆ n.properDivisors := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_properDivisors]
        rcases hx with rfl | rfl
        · exact ⟨one_dvd _, by omega⟩
        · exact ⟨Dvd.intro_left _ hmul, hdn⟩
      have hsum : ∑ x ∈ ({1, d} : Finset ℕ), x ≤ ∑ x ∈ n.properDivisors, x :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair (by omega)] at hsum
      unfold aliquotSum at h5
      have hd4 : d ≤ 4 := by omega
      have : n.minFac * d ≤ 4 * 4 := Nat.mul_le_mul (by omega) hd4
      omega

theorem iter_small : ∀ (t m : ℕ), m ≤ 1 → aliquotSum^[t] m ≤ 1 := by
  intro t
  induction t with
  | zero => intro m hm; exact hm
  | succ t ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    apply ih
    have h0 : aliquotSum 0 = 0 := by decide
    have h1 : aliquotSum 1 = 0 := by decide
    interval_cases m
    · rw [h0]; omega
    · rw [h1]; omega

theorem iter_odd_small (m0 t : ℕ) (hm : m0 = 1 ∨ m0 = 3 ∨ m0 = 5 ∨ m0 = 7) :
    aliquotSum^[t] m0 ≤ 1 ∨ aliquotSum^[t] m0 = m0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ t =>
    left
    rw [Function.iterate_succ_apply]
    apply iter_small
    have h1 : aliquotSum 1 = 0 := by decide
    have h3 : aliquotSum 3 = 1 := by decide
    have h5 : aliquotSum 5 = 1 := by decide
    have h7 : aliquotSum 7 = 1 := by decide
    rcases hm with rfl | rfl | rfl | rfl
    · rw [h1]; omega
    · rw [h3]
    · rw [h5]
    · rw [h7]

theorem sol (hG : StrongGoldbach) (k : ℕ) :
    (¬ InA363875 k ∧ k ≠ 5) ↔
      {m : ℕ | Odd m ∧ ∃ t : ℕ, aliquotSum^[t] m = k}.Infinite := by
  constructor
  · rintro ⟨hk, hk5⟩
    obtain ⟨m0, hodd, t, ht⟩ := not_not.mp hk
    by_cases h7 : 7 < m0
    · exact inf_of_big hG k m0 hodd h7 t ht
    · have hm : m0 = 1 ∨ m0 = 3 ∨ m0 = 5 ∨ m0 = 7 := by
        obtain ⟨r, hr⟩ := hodd
        omega
      have hcases := iter_odd_small m0 t hm
      rw [ht] at hcases
      have e90 : aliquotSum^[4] 9 = 0 := by decide
      have e91 : aliquotSum^[3] 9 = 1 := by decide
      have e93 : aliquotSum^[2] 9 = 3 := by decide
      have e497 : aliquotSum^[2] 49 = 7 := by decide
      have o9 : Odd 9 := by decide
      have o49 : Odd 49 := by decide
      have hk' : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 7 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · exact inf_of_big hG 0 9 o9 (by omega) 4 e90
      · exact inf_of_big hG 1 9 o9 (by omega) 3 e91
      · exact inf_of_big hG 3 9 o9 (by omega) 2 e93
      · exact inf_of_big hG 7 49 o49 (by omega) 2 e497
  · intro hinf
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm⟩ := hinf.nonempty
      exact fun h => h ⟨m, hm.1, hm.2⟩
    · rintro rfl
      apply hinf
      apply Set.Finite.subset (Set.finite_singleton 5)
      rintro m ⟨-, t, ht⟩
      cases t with
      | zero => exact ht
      | succ t =>
        rw [Function.iterate_succ_apply'] at ht
        exact absurd ht (untouchable_five _)

end OMA.SolA363875

theorem OMA.solution : type_of% @OMA.S_oeis_a363875.main := OMA.SolA363875.sol
