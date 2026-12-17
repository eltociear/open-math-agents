import OMAStatements.S_mo_489886

namespace OMA.P_mo_489886
open OMA.S_mo_489886 Polynomial

section
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

lemma epsA (D : Derivation K R R) (ε : R →ₐ[K] K) (hε : ∀ x, ε (D x) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) {n : ℕ} (f g : Fin n → R) (h : R) :
    ε (B h (current D f g) 0) = 0 := by
  simp [current, map_sum, Finsupp.finsetSum_apply, hB.1, hB.2.1, hε]

lemma tB (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K) (hε : ∀ x, ε (D x) = 0)
    (ht : ∀ x y, t (x*y) = ε x * t y + ε y * t x) (htt : ∀ x, t (D (D x)) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) {n : ℕ} (f g : Fin n → R) (h : R) :
    t (D (B h (current D f g) 0)) = 0 := by
  simp [current, map_sum, Finsupp.finsetSum_apply, hB.1, hB.2.1, Derivation.leibniz,
    smul_eq_mul, ht, hε, htt]

lemma epsC (D : Derivation K R R) (ε : R →ₐ[K] K) (hε : ∀ x, ε (D x) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) {n : ℕ} (f g : Fin n → R) (z : R) :
    ε (B (current D f g) z 0) = 0 := by
  rw [hB.2.2.2, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul]
  cases j with
  | zero => simp [epsA D ε hε B hB]
  | succ k => rw [Function.iterate_succ_apply', hε, mul_zero]

lemma Dneg (D : Derivation K R R) (j : ℕ) (u : R) : D ((-1:R)^j * u) = (-1:R)^j * D u := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_neg, Derivation.map_one_eq_zero]
  simp

lemma tD (D : Derivation K R R) (ε : R →ₐ[K] K) (t : R →ₗ[K] K) (hε : ∀ x, ε (D x) = 0)
    (ht : ∀ x y, t (x*y) = ε x * t y + ε y * t x) (htt : ∀ x, t (D (D x)) = 0)
    (B : LambdaBracket K R) (hB : localRules D B) {n : ℕ} (f g : Fin n → R) (z : R) :
    t (D (B (current D f g) z 0)) = 0 := by
  rw [hB.2.2.2, map_neg, map_sum, map_neg, map_sum, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Dneg, ht, hε, zero_mul, add_zero]
  cases j with
  | zero => simp [tB D ε t hε ht htt B hB]
  | succ k => rw [Function.iterate_succ_apply', htt, mul_zero]

lemma deriv_neg_self {f : K[X]} (h : derivative f = -f) : f = 0 := by
  by_contra hf
  by_cases hd : f.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at h hf
    simp only [derivative_C] at h
    exact hf (neg_eq_zero.mp h.symm)
  · have := Polynomial.natDegree_derivative_lt hd
    rw [h, Polynomial.natDegree_neg] at this
    omega

end
end OMA.P_mo_489886

open OMA.P_mo_489886 in
/-- Expand both brackets by Leibniz and sesquilinearity; ε kills every D-image and skewness transfers ε(B x z 0)=0, so κ = ε(B x y 1) = 0 and t(B x y 0) = 0; the polynomial part is a degree count. -/
theorem OMA.solution : type_of% @OMA.S_mo_489886.main := by
  intro K _
  refine ⟨?_, ?_⟩
  · intro R _ _ D ε t hε ht htt B hB n m l f g h k a b κ h0 h1
    have hC := epsC D ε hε B hB f g
    have hD := tD D ε t hε ht htt B hB f g
    generalize OMA.S_mo_489886.current D f g = x at *
    refine ⟨?_, ?_⟩
    · have := congrArg ε h1
      simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
      rw [← this]
      simp [OMA.S_mo_489886.current, map_sum, Finsupp.finsetSum_apply, hB.1, hB.2.2.1, hε, hC]
    · have := congrArg t h0
      have e2 : t (OMA.S_mo_489886.current D a b) = ∑ i, ε (b i) * t (D (a i)) := by
        simp [OMA.S_mo_489886.current, map_sum, ht, hε]
      rw [← e2, ← this]
      simp [OMA.S_mo_489886.current, map_sum, Finsupp.finsetSum_apply, hB.1, hB.2.1, ht, hε, hC, hD]
  · rintro ⟨f, g, h, k, hf, hg, hfg⟩
    rw [deriv_neg_self hf, deriv_neg_self hg] at hfg
    simp at hfg
