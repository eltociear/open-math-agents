import OMAStatements.S_mo_420848
import Mathlib

namespace OMA.P_mo_420848
open OMA.S_mo_420848 MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

lemma comm (p q : Fin n × Bool) (h : MvPolynomial (Fin n × Bool) k) :
    pderiv p (pderiv q h) = pderiv q (pderiv p h) := by
  classical
  have e : ⁅(pderiv p : Derivation k (MvPolynomial (Fin n × Bool) k) (MvPolynomial (Fin n × Bool) k)),
        (pderiv q : Derivation k (MvPolynomial (Fin n × Bool) k) (MvPolynomial (Fin n × Bool) k))⁆ = 0 := by
    apply derivation_ext
    intro i
    rw [Derivation.commutator_apply, pderiv_X, pderiv_X]
    simp only [Pi.single_apply]
    split_ifs <;> simp
  have h2 := DFunLike.congr_fun e h
  rw [Derivation.commutator_apply] at h2
  exact sub_eq_zero.1 h2

lemma inj (σ : Equiv.Perm (Fin n)) :
    Function.Injective (fun p : Fin n × Bool => (σ p.1, p.2)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Prod.ext h.1 h.2

lemma ren (σ : Equiv.Perm (Fin n)) (h : MvPolynomial (Fin n × Bool) k)
    (hs : IsSymPoly h) (q : Fin n × Bool) :
    pderiv (σ q.1, q.2) h = rename (fun p : Fin n × Bool => (σ p.1, p.2)) (pderiv q h) := by
  have := pderiv_rename (R := k) (inj σ) q h
  rw [show rename (fun p : Fin n × Bool => (σ p.1, p.2)) h = h from hs σ] at this
  exact this

lemma sym1 (σ : Equiv.Perm (Fin n)) (h : MvPolynomial (Fin n × Bool) k)
    (hs : IsSymPoly h) (q : Fin n × Bool) :
    constantCoeff (pderiv (σ q.1, q.2) h) = constantCoeff (pderiv q h) := by
  rw [ren σ h hs q, constantCoeff_rename]

lemma sym2 (σ : Equiv.Perm (Fin n)) (h : MvPolynomial (Fin n × Bool) k)
    (hs : IsSymPoly h) (q p : Fin n × Bool) :
    constantCoeff (pderiv (σ q.1, q.2) (pderiv (σ p.1, p.2) h)) =
      constantCoeff (pderiv q (pderiv p h)) := by
  rw [ren σ h hs p]
  have := pderiv_rename (R := k) (inj σ) q (pderiv p h)
  rw [this, constantCoeff_rename]

lemma contra (hn : 2 ≤ n)
    (H : ∀ (ω : Fin n × Bool → MvPolynomial (Fin n × Bool) k),
        IsSymForm ω →
        ∃ (m : ℕ) (g f : Fin m → MvPolynomial (Fin n × Bool) k),
          (∀ r : Fin m, IsSymPoly (g r) ∧ IsSymPoly (f r)) ∧
          (∀ p : Fin n × Bool, ω p = ∑ r : Fin m, g r * MvPolynomial.pderiv p (f r))) :
    False := by
  classical
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  obtain ⟨m, g, f, hs, hω⟩ := H (fun p => if p.2 then X (p.1, false) else 0) (by
    rintro σ ⟨i, b⟩
    cases b
    · simp
    · simp [permAct])
  have hne : ((⟨1, h1⟩ : Fin n), false) ≠ ((⟨0, h0⟩ : Fin n), false) := by
    intro h
    have := congrArg (fun p : Fin n × Bool => p.1.1) h
    simp at this
  have hA : (X ((⟨0, h0⟩ : Fin n), false) : MvPolynomial (Fin n × Bool) k) =
      ∑ r : Fin m, g r * pderiv ((⟨0, h0⟩ : Fin n), true) (f r) := by
    have := hω ((⟨0, h0⟩ : Fin n), true)
    simpa using this
  have hB : (0 : MvPolynomial (Fin n × Bool) k) =
      ∑ r : Fin m, g r * pderiv ((⟨0, h0⟩ : Fin n), false) (f r) := by
    have := hω ((⟨0, h0⟩ : Fin n), false)
    simpa using this
  have key : ∀ r : Fin m,
      constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), false)
          (g r * pderiv ((⟨0, h0⟩ : Fin n), true) (f r)))
      - constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), false)
          (g r * pderiv ((⟨0, h0⟩ : Fin n), true) (f r)))
      - constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), true)
          (g r * pderiv ((⟨0, h0⟩ : Fin n), false) (f r)))
      + constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), true)
          (g r * pderiv ((⟨0, h0⟩ : Fin n), false) (f r))) = 0 := by
    intro r
    have g1 : constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), false) (g r)) =
        constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), false) (g r)) := by
      have := sym1 (Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, h1⟩) (g r) (hs r).1 ((⟨0, h0⟩ : Fin n), false)
      simpa using this
    have g2 : constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), true) (g r)) =
        constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), true) (g r)) := by
      have := sym1 (Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, h1⟩) (g r) (hs r).1 ((⟨0, h0⟩ : Fin n), true)
      simpa using this
    have s2 : constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), false)
          (pderiv ((⟨0, h0⟩ : Fin n), true) (f r))) =
        constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), false)
          (pderiv ((⟨1, h1⟩ : Fin n), true) (f r))) := by
      have := sym2 (Equiv.swap (⟨0, h0⟩ : Fin n) ⟨1, h1⟩) (f r) (hs r).2
        ((⟨0, h0⟩ : Fin n), false) ((⟨1, h1⟩ : Fin n), true)
      simpa using this
    have c1 := comm (k := k) ((⟨0, h0⟩ : Fin n), true) ((⟨0, h0⟩ : Fin n), false) (f r)
    have c2 := comm (k := k) ((⟨1, h1⟩ : Fin n), true) ((⟨0, h0⟩ : Fin n), false) (f r)
    rw [pderiv_mul, pderiv_mul, pderiv_mul, pderiv_mul]
    simp only [map_add, map_mul]
    rw [g1, g2, s2, c1, c2]
    ring
  have eA0 := congrArg (fun P => constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), false) P)) hA
  have eA1 := congrArg (fun P => constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), false) P)) hA
  have eB0 := congrArg (fun P => constantCoeff (pderiv ((⟨0, h0⟩ : Fin n), true) P)) hB
  have eB1 := congrArg (fun P => constantCoeff (pderiv ((⟨1, h1⟩ : Fin n), true) P)) hB
  simp only [map_sum, map_zero, pderiv_X_self, map_one] at eA0 eB0 eB1
  simp only [map_sum] at eA1
  rw [pderiv_X_of_ne hne.symm, map_zero] at eA1
  have T := Finset.sum_eq_zero (fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) => key r)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← eA0, ← eA1, ← eB0, ← eB1] at T
  simp at T

end OMA.P_mo_420848

/-- For every field and n ≥ 2 the invariant form ∑ x_i dy_i is not of the form ∑ g_r df_r: the functional taking constant terms of ∂_{x_0}ω_{y_0} − ∂_{x_1}ω_{y_0} − ∂_{y_0}ω_{x_0} + ∂_{y_1}ω_{x_0} vanishes on every g·df with g, f symmetric (swap symmetry plus commuting partials) but equals 1 on this form. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420848.main) := by
  rintro ⟨k, _, _, n, hn, H⟩
  exact OMA.P_mo_420848.contra hn H
