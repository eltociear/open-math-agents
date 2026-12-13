import OMAStatements.S_mo_148656
import Mathlib

namespace OMA.Pre148656
open OMA.S_mo_148656 Matrix

def dvec (K : Type) [Field K] : Index → K := Sum.elim ![-1, 1, 1] ![-1, 1, 1]

theorem flip_mem (K : Type) [Field K] :
    Matrix.diagonal (dvec K) ∈ Matrix.symplecticGroup (Fin 3) K := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, dvec, Matrix.diagonal_transpose]

theorem flip_highest (K : Type) [Field K] :
    cong ⟨Matrix.diagonal (dvec K), flip_mem K⟩ (highest K) = -highest K := by
  unfold cong highest
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [dvec, Matrix.diagonal_transpose]

theorem three_zero (K : Type) [Field K] [CharP K 3] : (3 : K) = 0 := by
  have h := CharP.cast_eq_zero K 3
  exact_mod_cast h

end OMA.Pre148656

open OMA.S_mo_148656 OMA.Pre148656 in
theorem OMA.solution : type_of% @OMA.S_mo_148656.main := by
  intro K _ _ _
  have h3 : (3 : K) = 0 := three_zero K
  refine ⟨?_, ⟨LinearMap.id, ?_, ?_⟩, ?_⟩
  · intro d e hde
    have h1 := congrFun (congrFun (congrFun hde (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)) (Sum.inl 0)) (Sum.inl 1)
    have h2 := congrFun (congrFun (congrFun hde (Matrix.single (Sum.inl 0) (Sum.inl 1) 1)) (Sum.inl 1)) (Sum.inl 0)
    have h3 := congrFun (congrFun (congrFun hde (Matrix.single (Sum.inl 0) (Sum.inr 0) 1)) (Sum.inl 1)) (Sum.inr 1)
    simp [brauerAction, form, Matrix.J, Matrix.single_apply, Fintype.sum_sum_type, Fin.sum_univ_three] at h1 h2 h3
    funext i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · intro h
    have := congrArg (fun f : K →ₗ[K] K => f 1) h
    simp at this
  · intro d x
    simp only [LinearMap.id_coe, id_eq, columnCell, emptyCell]
    linear_combination (2 * d 2 * x) * h3
  · intro f hf
    have hmem : highest K ∈ weyl K := by
      have : cong 1 (highest K) ∈ weyl K := Submodule.subset_span ⟨1, rfl⟩
      simpa [cong] using this
    have hc : f ⟨highest K, hmem⟩ = 0 := by
      have h := hf ⟨Matrix.diagonal (dvec K), flip_mem K⟩ ⟨highest K, hmem⟩ (-⟨highest K, hmem⟩)
        (by simpa using (flip_highest K).symm)
      rw [map_neg] at h
      linear_combination h + (f ⟨highest K, hmem⟩) * h3
    ext ⟨x, hx⟩
    simp only [LinearMap.zero_apply]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      rw [hf g ⟨highest K, hmem⟩ _ rfl, hc]
    | zero => exact map_zero f
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, Submodule.add_mem _ hx hy⟩ : weyl K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add, ihx, ihy, add_zero]
    | smul a x hx ih =>
      have : (⟨a • x, Submodule.smul_mem _ a hx⟩ : weyl K) = a • ⟨x, hx⟩ := rfl
      rw [this, map_smul, ih, smul_zero]
