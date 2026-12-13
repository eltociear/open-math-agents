import OMAStatements.S_mo_229719
import Mathlib

namespace OMA.P_mo_229719
open OMA.S_mo_229719

theorem D_sub {n : ℕ} {A V : Type*} [Ring A] [AddCommGroup V] [Module ℝ V] [Module A V]
    (e : Fin n → A) (d : Fin n → V →ₗ[ℝ] V) (u w : V) :
    cliffordDirac e d (u - w) = cliffordDirac e d u - cliffordDirac e d w := by
  simp only [cliffordDirac, map_sub, smul_sub, Finset.sum_sub_distrib]

theorem D_add {n : ℕ} {A V : Type*} [Ring A] [AddCommGroup V] [Module ℝ V] [Module A V]
    (e : Fin n → A) (d : Fin n → V →ₗ[ℝ] V) (u w : V) :
    cliffordDirac e d (u + w) = cliffordDirac e d u + cliffordDirac e d w := by
  simp only [cliffordDirac, map_add, smul_add, Finset.sum_add_distrib]

theorem D_sq {n : ℕ} {A V : Type*} [Ring A] [Module ℝ A] [AddCommGroup V] [Module ℝ V]
    [Module A V] [IsScalarTower ℝ A V]
    (e : Fin n → A) (ε : Fin n → ℝ) (d : Fin n → V →ₗ[ℝ] V)
    (h1 : ∀ k, e k * e k = (ε k) • (1 : A))
    (h2 : ∀ j k, j ≠ k → e j * e k + e k * e j = 0)
    (h3 : ∀ k (a : A) (v : V), d k (a • v) = a • d k v)
    (h4 : ∀ j k v, d j (d k v) = d k (d j v)) (v : V) :
    cliffordDirac e d (cliffordDirac e d v) = ∑ k : Fin n, (ε k) • d k (d k v) := by
  have hS : cliffordDirac e d (cliffordDirac e d v)
      = ∑ j : Fin n, ∑ k : Fin n, (e j * e k) • d j (d k v) := by
    simp only [cliffordDirac, map_sum, h3, Finset.smul_sum, mul_smul]
  have hS' : cliffordDirac e d (cliffordDirac e d v)
      = ∑ j : Fin n, ∑ k : Fin n, (e k * e j) • d j (d k v) := by
    rw [hS]
    calc ∑ j : Fin n, ∑ k : Fin n, (e j * e k) • d j (d k v)
        = ∑ k : Fin n, ∑ j : Fin n, (e j * e k) • d j (d k v) := Finset.sum_comm
      _ = ∑ j : Fin n, ∑ k : Fin n, (e k * e j) • d j (d k v) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h4]
  have hsum : cliffordDirac e d (cliffordDirac e d v) + cliffordDirac e d (cliffordDirac e d v)
      = ∑ j : Fin n, (2 : ℝ) • ((ε j) • d j (d j v)) := by
    nth_rewrite 1 [hS]
    rw [hS', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← add_smul]
    rw [Finset.sum_eq_single j]
    · rw [h1, add_smul, smul_assoc, one_smul, two_smul]
    · intro k _ hk
      rw [h2 j k hk.symm, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have h2S : (2 : ℝ) • cliffordDirac e d (cliffordDirac e d v)
      = (2 : ℝ) • ∑ k : Fin n, (ε k) • d k (d k v) :=
    calc (2 : ℝ) • cliffordDirac e d (cliffordDirac e d v)
        = cliffordDirac e d (cliffordDirac e d v) + cliffordDirac e d (cliffordDirac e d v) :=
          two_smul ℝ _
      _ = ∑ j : Fin n, (2 : ℝ) • ((ε j) • d j (d j v)) := hsum
      _ = (2 : ℝ) • ∑ k : Fin n, (ε k) • d k (d k v) := Finset.smul_sum.symm
  exact smul_right_injective V (two_ne_zero) h2S

end OMA.P_mo_229719

/-- Expanding D∘D as a double sum and symmetrizing, the anticommutation kills off-diagonal terms and leaves the pseudo-Laplacian; the Cauchy–Riemann factorization follows since ∂₀ commutes with D. -/
theorem OMA.solution : type_of% @OMA.S_mo_229719.main := by
  intro n A V _ _ _ _ _ _ e ε d h1 h2 h3 h4
  refine ⟨OMA.P_mo_229719.D_sq e ε d h1 h2 h3 h4, ?_⟩
  intro hε d₀ h5 h6 v
  have hD0 : ∀ w : V, d₀ (OMA.S_mo_229719.cliffordDirac e d w)
      = OMA.S_mo_229719.cliffordDirac e d (d₀ w) := by
    intro w
    simp only [OMA.S_mo_229719.cliffordDirac, map_sum, h5, h6]
  have hsq : OMA.S_mo_229719.cliffordDirac e d (OMA.S_mo_229719.cliffordDirac e d v)
      = - ∑ k : Fin n, d k (d k v) := by
    rw [OMA.P_mo_229719.D_sq e ε d h1 h2 h3 h4, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hε, neg_one_smul]
  constructor
  · rw [OMA.P_mo_229719.D_sub, map_sub, hD0, hsq]
    abel
  · rw [OMA.P_mo_229719.D_add, map_add, hD0, hsq]
    abel
