import OMAStatements.S_mo_85187
import Mathlib

namespace OMA.P_mo_85187
open OMA.S_mo_85187

theorem aux_dvd (p : Nat) : ∀ fuel n, stripPrimeAux p fuel n ∣ n
  | 0, n => by simp [stripPrimeAux]
  | fuel + 1, n => by
      unfold stripPrimeAux
      split
      · next h =>
        exact (aux_dvd p fuel (n / p)).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero h.2.2))
      · exact dvd_rfl

theorem fold_dvd : ∀ (S : List Nat) (acc : Nat),
    S.foldl (fun acc p => stripPrime p acc) acc ∣ acc
  | [], acc => dvd_rfl
  | x :: S, acc => by
      simp only [List.foldl]
      exact (fold_dvd S _).trans (aux_dvd x _ _)

theorem aux_ne (p : Nat) (hp : 2 ≤ p) : ∀ fuel n, n ≠ 0 → n ≤ fuel → ¬ p ∣ stripPrimeAux p fuel n
  | 0, n, hn, hf => by omega
  | fuel + 1, n, hn, hf => by
      unfold stripPrimeAux
      split
      · next h =>
        have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h.2.2
        apply aux_ne p hp fuel (n / p)
        · intro h0
          rw [Nat.div_eq_zero_iff] at h0
          rcases h0 with h0 | h0
          · omega
          · exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        · have := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by omega : 1 < p)
          omega
      · next h =>
        intro hd
        exact h ⟨hp, hn, Nat.mod_eq_zero_of_dvd hd⟩

theorem ne_zero_of_dvd' {a b : Nat} (h : a ∣ b) (hb : b ≠ 0) : a ≠ 0 := by
  rintro rfl; exact hb (zero_dvd_iff.mp h)

theorem fold_ndvd : ∀ (S : List Nat) (acc : Nat), acc ≠ 0 → (∀ p ∈ S, 2 ≤ p) →
    ∀ p ∈ S, ¬ p ∣ S.foldl (fun acc p => stripPrime p acc) acc
  | [], _, _, _ => by simp
  | x :: S, acc, hacc, hS => by
      intro p hp
      simp only [List.foldl]
      have h1 : stripPrime x acc ≠ 0 := ne_zero_of_dvd' (aux_dvd x _ _) hacc
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro hd
        exact aux_ne p (hS p (by simp)) acc acc hacc le_rfl
          (hd.trans (fold_dvd S _))
      · exact fold_ndvd S _ h1 (fun r hr => hS r (by simp [hr])) p hp'

theorem toPrime {p : Nat} (h : IsPrimeNat p) : Nat.Prime p := by
  rw [Nat.prime_iff]
  refine ⟨by have := h.1; omega, ?_, fun a b hab => h.2 a b hab⟩
  rw [Nat.isUnit_iff]; have := h.1; omega

theorem ofPrime {p : Nat} (h : Nat.Prime p) : IsPrimeNat p :=
  ⟨h.two_le, fun a b hab => (Nat.Prime.dvd_mul h).mp hab⟩

theorem aux_keep (p q : Nat) (hq : IsPrimeNat q) (hqp : ¬ q ∣ p) :
    ∀ fuel n, q ∣ n → q ∣ stripPrimeAux p fuel n
  | 0, n, h => by simpa [stripPrimeAux] using h
  | fuel + 1, n, h => by
      unfold stripPrimeAux
      split
      · next hc =>
        apply aux_keep p q hq hqp fuel
        have hd : p ∣ n := Nat.dvd_of_mod_eq_zero hc.2.2
        have e : n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
        rw [e] at h
        rcases hq.2 _ _ h with h' | h'
        · exact absurd h' hqp
        · exact h'
      · exact h

theorem fold_keep (q : Nat) (hq : IsPrimeNat q) : ∀ (S : List Nat) (acc : Nat),
    (∀ p ∈ S, ¬ q ∣ p) → q ∣ acc → q ∣ S.foldl (fun acc p => stripPrime p acc) acc
  | [], _, _, h => h
  | x :: S, acc, hS, h => by
      simp only [List.foldl]
      exact fold_keep q hq S _ (fun p hp => hS p (by simp [hp]))
        (aux_keep x q hq (hS x (by simp)) _ _ h)

theorem sound (S : List Nat) (n q : Nat) (hS : ∀ p ∈ S, IsPrimeNat p) (hq : IsPrimeNat q)
    (hqn : q ∣ n) (h1 : stripPrimes S n = 1) : q ∈ S := by
  by_contra hqS
  have hnd : ∀ p ∈ S, ¬ q ∣ p := by
    intro p hp hd
    have := (Nat.prime_dvd_prime_iff_eq (toPrime hq) (toPrime (hS p hp))).mp hd
    exact hqS (this ▸ hp)
  have := fold_keep q hq S n hnd hqn
  unfold stripPrimes at h1
  rw [h1] at this
  have := Nat.le_of_dvd one_pos this
  have := hq.1
  omega

theorem fold_zero : ∀ (S : List Nat), S.foldl (fun acc p => stripPrime p acc) 0 = 0
  | [] => rfl
  | x :: S => by simp only [List.foldl]; exact fold_zero S

end OMA.P_mo_85187

open OMA.S_mo_85187 OMA.P_mo_85187 in
/-- The discriminant identities are ring identities; stripPrimes is analysed by induction on the fuel and the list (divisibility, removal of each p, preservation of other prime divisors), and the concrete curve is a kernel computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_85187.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B x
    simp only [cubicVal, cubicDeriv, redDisc]
    ring
  · intro A B x m h1 h2
    have e : (27 * B - 18 * A * x) * cubicVal A B x +
      (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
      simp only [cubicVal, cubicDeriv, redDisc]; ring
    rw [← e]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  · intro A B u
    simp only [weierstrassDisc, weierstrassC4, redDisc]
    constructor <;> ring
  · intro S n
    exact fold_dvd S n
  · intro S n hn hS
    exact fold_ndvd S n hn hS
  · exact sound
  · intro S
    unfold stripPrimes
    induction S with
    | nil => rfl
    | cons x S ih =>
      simp only [List.foldl]
      have : stripPrime x 1 = 1 := by
        unfold stripPrime
        simp only [stripPrimeAux]
        split
        · next h =>
          have := Nat.le_of_dvd one_pos (Nat.dvd_of_mod_eq_zero h.2.2)
          omega
        · rfl
      rw [this, ih]
  · intro S p n hp hS h1
    have hpp := toPrime (hS p hp)
    have hn : n ≠ 0 := by
      rintro rfl
      have : stripPrimes S 0 = 0 := fold_zero S
      omega
    have hpn : p * n ≠ 0 := Nat.mul_ne_zero hpp.ne_zero hn
    set r := stripPrimes S (p * n) with hr
    have hrd : r ∣ p * n := fold_dvd S _
    have hr0 : r ≠ 0 := ne_zero_of_dvd' hrd hpn
    by_contra hr1
    have hq := Nat.minFac_prime hr1
    have hqd : r.minFac ∣ p * n := (Nat.minFac_dvd r).trans hrd
    have hqS : r.minFac ∈ S := by
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hpp).mp h]; exact hp
      · exact sound S n _ hS (ofPrime hq) h h1
    exact fold_ndvd S (p * n) hpn (fun r hr => (hS r hr).1) _ hqS (Nat.minFac_dvd r)
  · refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
