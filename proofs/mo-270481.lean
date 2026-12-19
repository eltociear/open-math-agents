import OMAStatements.S_mo_270481
import Mathlib.FieldTheory.RatFunc.Degree

namespace OMA.P_mo_270481
open Polynomial

theorem fin_set {K : Type} [Field K] (p : ℕ) (hp : p.Prime) (A B : K[X]) :
    {x : K | B.eval (x^p) ≠ 0 ∧ A.eval (x^p) = x * B.eval (x^p)}.Finite := by
  set F : K[X] := expand K p A - X * expand K p B with hFdef
  by_cases hF : F = 0
  · have hB : B = 0 := by
      ext m
      have h := congrArg (fun f : K[X] => f.coeff (p * m + 1)) hF
      simp only [hFdef, coeff_sub, coeff_X_mul, coeff_zero] at h
      rw [coeff_expand hp.pos, if_neg, coeff_expand_mul'  hp.pos] at h
      · simpa using h.symm
      · intro hd
        have := (Nat.dvd_add_right (dvd_mul_right p m)).mp hd
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    apply Set.Finite.subset Set.finite_empty
    intro x hx
    simp [hB] at hx
  · apply (Polynomial.finite_setOfPred_isRoot hF).subset
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [hFdef, IsRoot, expand_eval, hx.2]

end OMA.P_mo_270481

open Polynomial in
/-- Frobenius is bijective on a perfect field; A(x^p) - x B(x^p) is a nonzero polynomial unless B = 0
(compare coefficients at p*m+1), so each exceptional set is finite and K is infinite; for countable K
enumerate K, avoid finitely many values, and X ∈ K(X) is not a constant. -/
theorem OMA.solution : type_of% @OMA.S_mo_270481.main := by
  intro K _ _ p hp _
  refine ⟨⟨?_, fun A B => OMA.P_mo_270481.fin_set p hp.out A B, ?_⟩, ?_⟩
  · exact bijective_frobenius K p
  · intro n A B
    have hfin : (⋃ i, {x : K | (B i).eval (x^p) ≠ 0 ∧
        (A i).eval (x^p) = x * (B i).eval (x^p)}).Finite :=
      Set.finite_iUnion fun i => OMA.P_mo_270481.fin_set p hp.out (A i) (B i)
    obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
    refine ⟨x, fun i => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and] at hx
    by_cases h : (B i).eval (x^p) = 0
    · exact Or.inl h
    · exact Or.inr (hx i h)
  · intro _
    classical
    obtain ⟨c, hc⟩ := exists_surjective_nat K
    refine ⟨c, fun a => ?_, fun s => ?_, ⟨fun _ => RatFunc.X, fun i h => ?_⟩⟩
    · obtain ⟨i, hi⟩ := hc (a 0); exact ⟨i, hi.symm⟩
    · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s.image c)
      refine ⟨fun _ => x, fun i hi h => hx ?_⟩
      exact Finset.mem_image.mpr ⟨i, hi, h.symm⟩
    · have := congrArg RatFunc.intDegree h
      rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C, RatFunc.intDegree_X] at this
      exact one_ne_zero this
