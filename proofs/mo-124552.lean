import OMAStatements.S_mo_124552
open Finset in
/-- Expand the Frobenius square of a weighted sum of rank-one terms and collapse cross terms by orthonormality; the truncation residual is the complementary sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n r σ u v hu hv k
  have key : ∀ S : Finset (Fin r),
      OMA.S_mo_124552.frobSq (OMA.S_mo_124552.svdSum S σ u v) = ∑ s ∈ S, σ s ^ 2 := by
    intro S
    unfold OMA.S_mo_124552.frobSq OMA.S_mo_124552.svdSum
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    calc ∑ i : Fin m, ∑ j : Fin n, (∑ s ∈ S, σ s * (u s i * v s j)) ^ 2
        = ∑ i : Fin m, ∑ j : Fin n, ∑ s ∈ S, ∑ t ∈ S,
            σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          rw [sq, Finset.sum_mul_sum]
          exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
      _ = ∑ i : Fin m, ∑ s ∈ S, ∑ t ∈ S, ∑ j : Fin n,
            σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s ∈ S, ∑ t ∈ S, ∑ i : Fin m, ∑ j : Fin n,
            σ s * σ t * (u s i * u t i) * (v s j * v t j) := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ s ∈ S, ∑ t ∈ S, σ s * σ t * (dotProduct (u s) (u t) * dotProduct (v s) (v t)) := by
          refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
          simp only [dotProduct]
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          simp only [Finset.mul_sum]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = ∑ s ∈ S, σ s ^ 2 := by
          refine sum_congr rfl fun s hs => ?_
          simp only [hu, hv]
          rw [Finset.sum_eq_single_of_mem s hs]
          · simp [sq]
          · intro t _ hts
            simp [Ne.symm hts]
  have hsplit : OMA.S_mo_124552.svdSum Finset.univ σ u v =
      OMA.S_mo_124552.svdSum (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v +
      OMA.S_mo_124552.svdSum (Finset.univ.filter (fun s : Fin r => k ≤ s.val)) σ u v := by
    unfold OMA.S_mo_124552.svdSum
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r => s.val < k)]
    simp only [not_lt]
  have hsq : ∑ s : Fin r, σ s ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s : Fin r => s.val < k), σ s ^ 2 +
      ∑ s ∈ Finset.univ.filter (fun s : Fin r => k ≤ s.val), σ s ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin r => s.val < k)]
    simp only [not_lt]
  have hdiff : OMA.S_mo_124552.svdSum Finset.univ σ u v -
      OMA.S_mo_124552.svdSum (Finset.univ.filter (fun s : Fin r => s.val < k)) σ u v =
      OMA.S_mo_124552.svdSum (Finset.univ.filter (fun s : Fin r => k ≤ s.val)) σ u v := by
    rw [hsplit]; abel
  simp only
  rw [hdiff, key, key, key, hsq]
  exact ⟨rfl, rfl, rfl⟩
