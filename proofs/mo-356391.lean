import OMAStatements.S_mo_356391
import Mathlib

namespace OMA.P_mo_356391
open OMA.S_mo_356391

theorem binom_eq : ∀ n k, binom n k = n.choose k := by
  intro n
  induction n with
  | zero => intro k; cases k <;> simp [binom]
  | succ n ih => intro k; cases k <;> simp [binom, Nat.choose, ih]

theorem natSumInt_eq : ∀ n (f : Nat → Int), natSumInt n f = ∑ k ∈ Finset.range n, f k := by
  intro n f
  induction n with
  | zero => simp [natSumInt]
  | succ n ih => simp [natSumInt, Finset.sum_range_succ, ih]

theorem key (p m k s : ℕ) (hp : p.Prime) (hm : m < p) (hk : k ≤ m) :
    signPow s * (binom m k : ℤ) % (p : ℤ) ≠ 0 := by
  rw [binom_eq]
  intro h
  have hd := Int.dvd_of_emod_eq_zero h
  have h1 : (p : ℤ) ∣ (m.choose k : ℤ) := by
    unfold signPow at hd; split_ifs at hd <;> simpa using hd
  have h2 : p ∣ m.choose k := by exact_mod_cast h1
  have h3 : p ∣ m.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hk, mul_assoc]
    exact dvd_mul_of_dvd_left h2 _
  rw [hp.dvd_factorial] at h3
  omega

theorem key' (p m k : ℕ) (hp : p.Prime) (hm : m < p) (hk : k ≤ m) :
    (binom m k : ℤ) % (p : ℤ) ≠ 0 := by
  have := key p m k 0 hp hm hk
  simpa [signPow] using this

def D5 : CMFrobData 2 where
  conj := ![1, 0, 3, 2]
  frob := ![2, 3, 0, 1]
  conj_invol := by decide
  conj_ne := by decide
  frob_comm_conj := by decide

theorem iter_D5 (k : ℕ) (x : Fin (2 * 2)) : iterFrob D5 k x = x ∨ iterFrob D5 k x = D5.frob x := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    show D5.frob (iterFrob D5 k x) = x ∨ D5.frob (iterFrob D5 k x) = D5.frob x
    rcases ih with h | h
    · right; rw [h]
    · left; rw [h]
      have hff : ∀ y : Fin (2 * 2), D5.frob (D5.frob y) = y := by decide
      exact hff x

end OMA.P_mo_356391

open OMA.S_mo_356391 OMA.P_mo_356391 in
/-- The Hasse sums have at most one nonzero term, a binomial C(m,k) with m < p hence prime to p; the CM-type parts are direct, with an explicit Fin 4 example. -/
theorem OMA.solution : type_of% @OMA.S_mo_356391.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp2
    have hP : p.Prime := Nat.prime_def.mpr ⟨hp.1, hp.2⟩
    refine ⟨fun h3 => ?_, fun h1 => ?_⟩
    · unfold hasseGaussian
      simp only []
      rw [natSumInt_eq, Finset.sum_eq_zero]
      · rfl
      · intro k _; rw [if_neg (by omega)]
    · unfold hasseGaussian
      simp only []
      rw [natSumInt_eq, Finset.sum_eq_single ((p - 1) / 2 / 2)]
      · rw [if_pos (by omega)]
        exact key p _ _ _ hP (by omega) (by omega)
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exfalso; apply h; simp; omega
  · intro p hp hp5
    have hP : p.Prime := Nat.prime_def.mpr ⟨hp.1, hp.2⟩
    refine ⟨fun h3 => ?_, fun h1 => ?_⟩
    · unfold hasseEisenstein
      simp only []
      rw [natSumInt_eq, Finset.sum_eq_zero]
      · rfl
      · intro k _; rw [if_neg (by omega)]
    · unfold hasseEisenstein
      simp only []
      rw [natSumInt_eq, Finset.sum_eq_single ((p - 1) / 3)]
      · rw [if_pos (by omega)]
        exact key' p _ _ hP (by omega) (by omega)
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exfalso; apply h; simp; omega
  · intro d D Φ hΦ ⟨x, k, hk⟩ hO
    have hit : ∀ j, Φ (iterFrob D j x) = Φ x := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => show Φ (D.frob (iterFrob D j x)) = Φ x; rw [hO, ih]
    have := hit k
    rw [hk, hΦ] at this
    cases h : Φ x <;> simp [h] at this
  · intro d D Φ hf x; rw [hf]
  · refine ⟨D5, ?_, by decide, ⟨![true, false, true, false], by unfold IsCMType; decide,
      by unfold IsOrdinary; decide⟩,
      ⟨![true, false, false, true], by unfold IsCMType; decide, by unfold IsOrdinary; decide⟩⟩
    intro x k h
    have hc1 : ∀ y : Fin (2 * 2), D5.conj y ≠ y := by decide
    have hc2 : ∀ y : Fin (2 * 2), D5.frob y ≠ D5.conj y := by decide
    rcases iter_D5 k x with h' | h' <;> rw [h'] at h
    · exact hc1 x h.symm
    · exact hc2 x h
