import OMAReductions.R_oeis_a281189_R1
import Mathlib

namespace OMA.A281189Step

open OMA.S_oeis_a281189

/-- Nonzero digits of `a + b ^ l * c` split as those of `a` and those of `c` when `a < b ^ l`. -/
lemma nz_add_pow_mul {b a c l : ℕ} (hb : 1 < b) (ha : a < b ^ l) (hc : 0 < c) :
    nz b (a + b ^ l * c) = nz b a + nz b c := by
  have hlen : (Nat.digits b a).length ≤ l := (Nat.digits_length_le_iff hb a).2 ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hlen
  have hd := Nat.digits_append_zeroes_append_digits (k := k) (n := a) hb hc
  rw [← hk] at hd
  unfold nz
  rw [← hd, List.filter_append, List.filter_append]
  have hz : (List.replicate k 0).filter (fun x => decide (x ≠ 0)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [List.eq_of_mem_replicate hx]
  rw [hz, List.append_nil, ← Multiset.coe_add]

end OMA.A281189Step

open OMA.S_oeis_a281189 OMA.A281189Step in
theorem OMA.solution : OMA.R_oeis_a281189_R1.H1 := by
  intro b q x k l hb hq hP hql hxk hmul
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h
      have : 0 < b ^ k := by positivity
      omega
    · exact h
  have hq1 : 1 < b ^ l := by
    have := hq.two_le
    omega
  have hm : (1 + b ^ l * x) * q = q + b ^ l * (x + b ^ k * 1) := by
    rw [mul_one]
    calc (1 + b ^ l * x) * q = q + b ^ l * (q * x) := by ring
      _ = _ := by rw [hmul]
  unfold SameDigits
  have hperm := Nat.perm_primeFactorsList_mul hP.ne_zero hq.ne_zero
  rw [(hperm.map (nz b)).sum_eq, List.map_append, List.sum_append,
    Nat.primeFactorsList_prime hP, Nat.primeFactorsList_prime hq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hm, nz_add_pow_mul hb hql (by omega), nz_add_pow_mul hb hxk one_pos,
    nz_add_pow_mul (a := 1) hb hq1 hx0]
  abel
