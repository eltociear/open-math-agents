import OMAStatements.S_mo_505913
import Mathlib

namespace OMA.P_mo_505913
open OMA.S_mo_505913

theorem eval_zero_right {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x : Λ) :
    E.eval x 0 = 0 := by
  have := E.add_right x 0 0; simp at this; linarith

theorem eval_sub_right {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (c x a : Λ) :
    E.eval c (x - a) = E.eval c x - E.eval c a := by
  have h1 := E.add_right c (x - a) a
  simp at h1; linarith

theorem eval_skew {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (x y : Λ) :
    E.eval x y = - E.eval y x := by
  have h := E.alt (x + y)
  rw [E.add_left, E.add_right, E.add_right, E.alt, E.alt] at h
  linarith

theorem part1 (X : Type) [AddCommGroup X] (A B : AddSubpred X) :
    Nonempty (Bijection
        { p : {x : X // A.mem x} × {y : X // B.mem y} // p.1.val + p.2.val = 0 }
        { x : X // A.mem x ∧ B.mem x }) := by
  refine ⟨⟨fun p => ⟨p.1.1.1, p.1.1.2, ?_⟩, fun x => ⟨(⟨x.1, x.2.1⟩, ⟨-x.1, B.neg_mem x.2.2⟩), by simp⟩,
    ?_, ?_⟩⟩
  · have h : p.1.1.1 = -p.1.2.1 := eq_neg_of_add_eq_zero_left p.2
    rw [h]; exact B.neg_mem p.1.2.2
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    have : b = -a := eq_neg_of_add_eq_zero_right h
    subst this
    rfl
  · intro y; rfl

theorem sum_iff {Λ : Type} [AddCommGroup Λ] (E : AlternatingForm Λ) (A : AddSubpred Λ) (x : Λ) :
    sumSublattice A (orthSublattice E A) x ↔ InPolarizationImage E A (restrictForm E A x) := by
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    funext c
    simp only [restrictForm]
    rw [E.add_right, hb c.1 c.2]; simp
  · rintro ⟨a, ha, h⟩
    refine ⟨a, x - a, ha, ?_, by abel⟩
    intro c hc
    have := congrFun h ⟨c, hc⟩
    simp only [restrictForm] at this
    rw [eval_sub_right, this]; simp

theorem part2 (Λ : Type) [AddCommGroup Λ] (E : AlternatingForm Λ) (A : AddSubpred Λ)
    (hnd : IsNonDegenerateOn E A) :
      (∀ x, A.mem x → orthSublattice E A x → x = 0) ∧
      (∀ x, (restrictForm E A x = fun _ => 0) ↔ orthSublattice E A x) ∧
      (∀ x, sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x)) ∧
      ((∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f) →
        (∀ f, IsAdditiveOn A f → ∃ x, restrictForm E A x = f ∧
          (InPolarizationImage E A f ↔ sumSublattice A (orthSublattice E A) x)) ∧
        (∀ x y, InPolarizationImage E A (fun a => restrictForm E A x a - restrictForm E A y a) ↔
          sumSublattice A (orthSublattice E A) (x - y))) := by
  refine ⟨?_, ?_, sum_iff E A, ?_⟩
  · intro x hx ho
    apply hnd x hx
    intro y hy
    rw [eval_skew, ho y hy]; simp
  · intro x
    constructor
    · intro h a ha
      exact congrFun h ⟨a, ha⟩
    · intro h; funext a; exact h a.1 a.2
  · intro hsurj
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨x, hx⟩ := hsurj f hf
      refine ⟨x, hx, ?_⟩
      rw [sum_iff, hx]
    · intro x y
      rw [sum_iff]
      have : restrictForm E A (x - y) = fun a => restrictForm E A x a - restrictForm E A y a := by
        funext a; simp only [restrictForm]; rw [eval_sub_right]
      rw [this]

theorem orthAd_iff (d : Nat) (b : Z4) : orthAd d b ↔ b.2.1 = 0 ∧ b.2.2.2 = (d : Int) * b.1 := by
  obtain ⟨b0, b1, b2, b3⟩ := b
  constructor
  · intro h
    have h1 := h (1, 0, 0, 0) (by simp [sublatticeAd])
    have h2 := h (0, (d : Int), 1, 0) (by simp [sublatticeAd])
    simp [stdSymplectic] at h1 h2
    constructor
    · simpa using h1
    · simp; linarith
  · rintro ⟨h1, h2⟩ ⟨a0, a1, a2, a3⟩ ⟨ha1, ha3⟩
    simp only at h1 h2 ha1 ha3
    simp only [stdSymplectic]
    subst h1 h2 ha1 ha3
    ring

theorem sumAd_iff (d : Nat) (v : Z4) :
    sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2) := by
  obtain ⟨v0, v1, v2, v3⟩ := v
  constructor
  · rintro ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨ha1, ha3⟩, hb, he⟩
    rw [orthAd_iff] at hb
    obtain ⟨hb1, hb3⟩ := hb
    simp only at ha1 ha3 hb1 hb3
    simp only [z4Add, Prod.mk.injEq] at he
    obtain ⟨_, e1, _, e3⟩ := he
    simp only
    refine ⟨⟨a2, ?_⟩, ⟨b0, ?_⟩⟩
    · rw [← e1, ha1, hb1]; ring
    · rw [← e3, ha3, hb3]; ring
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    simp only at hs ht
    refine ⟨(v0 - t, (d : Int) * s, s, 0), (t, 0, v2 - s, (d : Int) * t), ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [orthAd_iff]; exact ⟨rfl, rfl⟩
    · simp only [z4Add, Prod.mk.injEq]
      refine ⟨by ring, by rw [hs]; ring, by ring, by rw [ht]; ring⟩

theorem part3 (d : Nat) (hd : 0 < d) :
      (∀ v : Z4, sumAdBd d v ↔ ((d : Int) ∣ v.2.1 ∧ (d : Int) ∣ v.2.2.2)) ∧
      (∀ v : Z4, ∃ p : Fin d × Fin d, sumAdBd d (z4Add v (z4Neg (repZ4 d p)))) ∧
      (∀ p q : Fin d × Fin d, sumAdBd d (z4Add (repZ4 d p) (z4Neg (repZ4 d q))) → p = q) := by
  have hdI : (0 : Int) < d := by exact_mod_cast hd
  refine ⟨sumAd_iff d, ?_, ?_⟩
  · rintro ⟨v0, v1, v2, v3⟩
    have n1 := Int.emod_nonneg v1 hdI.ne'
    have n3 := Int.emod_nonneg v3 hdI.ne'
    have l1 := Int.emod_lt_of_pos v1 hdI
    have l3 := Int.emod_lt_of_pos v3 hdI
    refine ⟨(⟨(v1 % d).toNat, by omega⟩, ⟨(v3 % d).toNat, by omega⟩), ?_⟩
    rw [sumAd_iff]
    simp only [z4Add, z4Neg, repZ4]
    rw [Int.toNat_of_nonneg n1, Int.toNat_of_nonneg n3]
    refine ⟨⟨v1 / d, ?_⟩, ⟨v3 / d, ?_⟩⟩
    · rw [Int.emod_def]; ring
    · rw [Int.emod_def]; ring
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    rw [sumAd_iff] at h
    simp only [z4Add, z4Neg, repZ4] at h
    obtain ⟨h1, h2⟩ := h
    have e1 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
    have e2 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; omega)
    have : p1 = q1 := Fin.ext (by omega)
    have : p2 = q2 := Fin.ext (by omega)
    subst_vars; rfl

theorem part4 (d : Nat) (hd : 2 ≤ d) :
      (∀ v : Z4, ∃ a b, splitSublatticeA a ∧ orthSplitA d b ∧ z4Add a b = v) ∧
      ¬ ∃ a : Z4, splitSublatticeA a ∧ ∀ x : Z4, splitSublatticeA x → scaledSymplectic d x a = x.2.1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v0, v1, v2, v3⟩
    refine ⟨(v0, v1, 0, 0), (0, 0, v2, v3), ⟨rfl, rfl⟩, ?_, by simp [z4Add]⟩
    rintro ⟨a0, a1, a2, a3⟩ ⟨h2, h3⟩
    simp only at h2 h3
    subst h2 h3
    simp [scaledSymplectic, stdSymplectic]
  · rintro ⟨⟨a0, a1, a2, a3⟩, _, h⟩
    have := h (0, 1, 0, 0) ⟨rfl, rfl⟩
    simp [scaledSymplectic, stdSymplectic] at this
    have hdI : (2 : Int) ≤ d := by exact_mod_cast hd
    have h1 : (d : Int) * (-a0) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h' | h' <;> omega

end OMA.P_mo_505913

open OMA.P_mo_505913 in
/-- Direct algebra: kernel of addition ≅ intersection, skew-symmetry for the orthogonal sublattice, explicit coordinates on ℤ^4. -/
theorem OMA.solution : type_of% @OMA.S_mo_505913.main :=
  ⟨part1, part2, part3, part4⟩
