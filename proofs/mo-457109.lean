import OMAStatements.S_mo_457109
import Mathlib

namespace OMA.S_mo_457109.Pf

lemma key (n m p : ℕ) : n.factorization p * (n * m / p) = n.factorization p * (n / p) * m := by
  by_cases h : n.factorization p = 0
  · simp [h]
  · have hp : p ∣ n := Nat.dvd_of_factorization_pos h
    rw [mul_assoc, Nat.div_mul_right_comm hp]

noncomputable def dd (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p) * f p

lemma dd_sup (f : ℕ → ℕ) (n : ℕ) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    dd f n = ∑ p ∈ S, n.factorization p * (n / p) * f p := by
  unfold dd
  apply Finset.sum_subset hS
  intro p _ hp
  have : n.factorization p = 0 := by
    rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
  simp [this]

lemma dd_deriv (f : ℕ → ℕ) : IsArithDeriv (dd f) := by
  intro a b
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [dd]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [dd]
  have hS : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha.ne' hb.ne'
  rw [dd_sup f a (a*b).primeFactors (by rw [hS]; exact Finset.subset_union_left),
    dd_sup f b (a*b).primeFactors (by rw [hS]; exact Finset.subset_union_right), dd,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Nat.factorization_mul ha.ne' hb.ne']
  simp only [Finsupp.add_apply]
  have k1 := key a b p
  have k2 := key b a p
  rw [mul_comm b a] at k2
  calc (a.factorization p + b.factorization p) * (a * b / p) * f p
      = (a.factorization p * (a * b / p) + b.factorization p * (a * b / p)) * f p := by ring
    _ = (a.factorization p * (a / p) * b + b.factorization p * (b / p) * a) * f p := by
        rw [k1, k2]
    _ = _ := by ring

end OMA.S_mo_457109.Pf

open OMA.S_mo_457109 in
/-- Elementary: Leibniz forces D1=D0=0; arithmetic derivative built from factorizations, uniqueness by Nat.recOnMul; inner derivation by E12 on M2(Z); near-ring cancellation. -/
theorem OMA.solution : type_of% @OMA.S_mo_457109.main := by
  have p1 : ∀ d : Nat → Nat, IsArithDeriv d → d 0 = 0 ∧ d 1 = 0 := by
    intro d hd
    have h0 := hd 0 2
    have h1 := hd 1 1
    simp at h0 h1
    omega
  refine ⟨p1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨OMA.S_mo_457109.Pf.dd f, ⟨OMA.S_mo_457109.Pf.dd_deriv f, ?_⟩, ?_⟩
    · intro p hp
      simp [OMA.S_mo_457109.Pf.dd, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]
    · rintro d ⟨hd, hdp⟩
      have hd' := OMA.S_mo_457109.Pf.dd_deriv f
      have e0 := p1 d hd
      have e0' := p1 _ hd'
      funext n
      induction n using Nat.recOnMul with
      | zero => rw [e0.1, e0'.1]
      | one => rw [e0.2, e0'.2]
      | prime p hp =>
        rw [hdp p hp]
        simp [OMA.S_mo_457109.Pf.dd, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]
      | mul a b iha ihb => rw [hd, hd', iha, ihb]
  · intro d hd hadd n
    have h1 := (p1 d hd).2
    induction n with
    | zero => exact (p1 d hd).1
    | succ k ih => rw [hadd, ih, h1]
  · intro R _ D
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have a := h 1 1
      have b := h 0 0
      simp at a b
      exact ⟨by simpa using a, by simpa using b⟩
    · have a := h 1 1
      have b := h 0 0
      simp at a b
      exact ⟨by simpa using a, by simpa using b⟩
    · have a := h 1 1
      have b := h 0 0
      simp at a b
      exact ⟨by simpa using a, by simpa using b⟩
  · intro R _ D
    constructor
    · constructor
      · intro h a b; rw [h a b, mul_comm (D a) b]
      · intro h a b; rw [h a b, mul_comm b (D a)]
    · constructor
      · intro h a b; rw [h a b, mul_comm a (D b)]; abel
      · intro h a b; rw [h a b, mul_comm a (D b)]; abel
  · let c : Mat2Z := ⟨0, 1, 0, 0⟩
    let e : Mat2Z := ⟨1, 0, 0, 0⟩
    refine ⟨fun x => c * x - x * c, ?_, ?_, ?_, ?_⟩
    · intro a b; noncomm_ring
    · intro x y; noncomm_ring
    · intro h
      have := congrArg Mat2Z.a12 (h e e)
      revert this
      decide +kernel
    · intro h
      have := congrArg Mat2Z.a12 (h e e)
      revert this
      decide +kernel
  · intro N D hD
    have hone : D N.one = N.zero := by
      have h := hD N.one N.one
      rw [N.one_mul, N.one_mul, N.mul_one] at h
      have : N.add (N.neg (D N.one)) (D N.one) =
          N.add (N.neg (D N.one)) (N.add (D N.one) (D N.one)) := by rw [← h]
      rw [← N.add_assoc, N.neg_add_cancel, N.zero_add] at this
      exact this.symm
    have hzero : D N.zero = N.zero := by
      have h := hD N.zero N.zero
      rw [N.zero_mul, N.zero_mul, N.mul_zero, N.add_zero] at h
      exact h
    refine ⟨hone, hzero, fun hadd n => ?_⟩
    induction n with
    | zero => exact hzero
    | succ k ih =>
      show D (N.add (nearNatCast N k) N.one) = N.zero
      rw [hadd, ih, hone, N.add_zero]
