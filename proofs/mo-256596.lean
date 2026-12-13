import OMAStatements.S_mo_256596
import Mathlib

namespace OMA.P_mo_256596

open OMA.S_mo_256596
open scoped Kronecker

theorem leib_eq {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix A B = A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [leibnizMatrix, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem leib_sub {m n : ℕ} (A A' : Matrix (Fin m) (Fin m) ℂ) (B B' : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix (A - A') (B - B') = leibnizMatrix A B - leibnizMatrix A' B' := by
  ext p q
  simp only [leibnizMatrix, Matrix.sub_apply]
  split_ifs <;> ring

theorem leib_mul {m n : ℕ} (A C : Matrix (Fin m) (Fin m) ℂ) (B D : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix A B * leibnizMatrix C D =
      leibnizMatrix (A * C) (B * D) + (A ⊗ₖ D + C ⊗ₖ B) := by
  simp only [leib_eq, mul_add, add_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  abel

theorem leib_comm {m n : ℕ} (A C : Matrix (Fin m) (Fin m) ℂ) (B D : Matrix (Fin n) (Fin n) ℂ) :
    leibnizMatrix (A * C - C * A) (B * D - D * B) =
      leibnizMatrix A B * leibnizMatrix C D - leibnizMatrix C D * leibnizMatrix A B := by
  rw [leib_sub, leib_mul A C B D, leib_mul C A D B]
  abel

theorem leib_skew {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j, star (A j i) = -A i j) (hB : ∀ i j, star (B j i) = -B i j)
    (p q : Fin m × Fin n) :
    star (leibnizMatrix A B p q) = -leibnizMatrix A B q p := by
  simp only [leibnizMatrix]
  rw [star_add, neg_add]
  congr 1
  · by_cases h : p.2 = q.2
    · rw [if_pos h, if_pos h.symm, hA]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero, neg_zero]
  · by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm, hB]
    · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero, neg_zero]

theorem skew {α : Type} [Fintype α] (L : Matrix α α ℂ) (hL : ∀ p q, star (L p q) = -L q p)
    (f g : α → ℂ) :
    stdInner (L.mulVec f) g + stdInner f (L.mulVec g) = 0 := by
  simp only [stdInner, Matrix.mulVec, dotProduct, star_sum, star_mul', hL, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  ring

end OMA.P_mo_256596

/-- the Leibniz matrix is `A ⊗ 1 + 1 ⊗ B`, whose commutators and skew-adjointness are computed by Kronecker rules; orthogonal complements of invariant subspaces are invariant -/
theorem OMA.solution : type_of% @OMA.S_mo_256596.main := by
  refine ⟨?_, ?_⟩
  · intro g _ _ m n ρV ρW hVl hWl hVs hWs
    refine ⟨fun x y => ?_, fun x f₁ f₂ => ?_⟩
    · rw [hVl, hWl]
      exact OMA.P_mo_256596.leib_comm _ _ _ _
    · exact OMA.P_mo_256596.skew _
        (fun p q => OMA.P_mo_256596.leib_skew _ _ (hVs x) (hWs x) p q) f₁ f₂
  · intro g _ _ V _ _ _ ρ hskew U hU
    refine ⟨?_, Submodule.inf_orthogonal_eq_bot U,
      Submodule.sup_orthogonal_of_hasOrthogonalProjection⟩
    intro x v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have h1 := hskew x u v
    rw [hv (ρ x u) (hU x u hu), zero_add] at h1
    exact h1
