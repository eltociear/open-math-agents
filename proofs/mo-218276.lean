import OMAStatements.S_mo_218276
import Mathlib

/-- The derivative of s ↦ c^(-s) at 0 is -log c; summing and using log of the product identity gives the derivative shift -log detS, and exponentiating gives the determinant formula. -/
theorem OMA.solution : type_of% @OMA.S_mo_218276.main := by
  intro m ζ lam mu detS hζ hlam hmu hdet hprod ζ_PS
  have hpow : ∀ c : ℝ, 0 < c → HasDerivAt (fun s : ℝ => c ^ (-s)) (-Real.log c) 0 := by
    intro c hc
    convert HasDerivAt.const_rpow hc (hasDerivAt_neg (0 : ℝ)) using 1
    simp
  have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin m, ((mu i) ^ (-s) - (lam i) ^ (-s)))
      (∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hpow _ (hmu i)).fun_sub (hpow _ (hlam i)))
  have hall : HasDerivAt ζ_PS
      (deriv ζ 0 + ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i))) 0 :=
    hζ.hasDerivAt.add hsum
  have hval : ∑ i : Fin m, (-Real.log (mu i) - -Real.log (lam i)) = - Real.log detS := by
    have h1 : Real.log (∏ i, mu i) = ∑ i, Real.log (mu i) :=
      Real.log_prod (fun i _ => (hmu i).ne')
    have h2 : Real.log (∏ i, lam i) = ∑ i, Real.log (lam i) :=
      Real.log_prod (fun i _ => (hlam i).ne')
    rw [hprod, Real.log_mul hdet.ne' (Finset.prod_pos fun i _ => hlam i).ne', h2] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← h1]; ring
  rw [hval] at hall
  have hd : deriv ζ_PS 0 = deriv ζ 0 - Real.log detS := by rw [hall.deriv]; ring
  refine ⟨hall.differentiableAt, hd, ?_⟩
  unfold OMA.S_mo_218276.detZeta
  rw [hd, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hdet]
