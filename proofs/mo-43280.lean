import OMAStatements.S_mo_43280
import Mathlib

/-- Ring homomorphisms preserve idempotent decompositions; evaluating the commutation relation on a vector concentrated in degree i at degree i+1 kills the Bockstein; parity and divisibility a - b ∣ p(a) - p(b) give the arithmetic obstructions; Lagrange interpolation gives the rational projectors. -/
theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e h1 h2 h3
    have hsum : ∑ i ∈ s, ρ (e i) = 1 := by rw [← map_sum, h3, map_one]
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, hsum, fun m => ?_⟩
    · rw [← map_mul, h1 i hi]
    · rw [← map_mul, h2 i hi j hj hij, map_zero]
    · rw [← Finset.sum_smul, hsum, one_smul]
  · intro H _ β B hB P hsame hdiff hcomm i v
    have h := congrFun (hcomm i (Pi.single i v)) (i + 1)
    rw [hB, hsame, Pi.single_eq_same, hdiff i (i + 1) _ (Nat.succ_ne_self i)] at h
    exact h
  · intro R _ deg h
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, he⟩
      obtain ⟨k, hk⟩ := h e₀
      omega
    · intro x hx
      rw [hx]
      norm_num
  · intro a b p ha hb
    have h := Polynomial.sub_dvd_eval_sub a b p
    rwa [ha, hb, sub_zero] at h
  · rintro ⟨p, h2, h4⟩
    have h := Polynomial.sub_dvd_eval_sub 2 4 p
    rw [h2, h4, sub_zero] at h
    have h' : (2 : ℤ) ∣ 1 := by
      have e : (2 : ℤ) - 4 = -2 := by norm_num
      rw [e] at h
      exact (neg_dvd).1 h
    omega
  · refine ⟨Polynomial.C (1 / 3) * (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 4),
      Polynomial.C (-1 / 2) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 4),
      Polynomial.C (1 / 6) * (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply Polynomial.funext
      intro r
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one]
      ring
    all_goals
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      norm_num
