import OMAStatements.S_mo_47690
import Mathlib
/- Rewrite sumFin as Finset sums; C = 2I - A gives every identity by linearity, the doubled quiver splits Fin (n+n) into two halves, and the concrete cases are kernel computations. -/

namespace OMA.P_mo_47690
open OMA.S_mo_47690

theorem sumFin_eq (n : Nat) (f : Fin n → Int) : sumFin n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [sumFin, ih]
    rfl

theorem dot_eq {n : Nat} (u v : Fin n → Int) : dot u v = ∑ i, u i * v i := sumFin_eq _ _

theorem mv_eq {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) :
    matVec M v i = ∑ j, M i j * v j := sumFin_eq _ _

theorem cartan_eq {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix Q i j = (if i = j then 2 else 0) - adjInt Q i j := by
  unfold cartanMatrix adjInt
  split_ifs with h
  · subst h; simp [Q.adj_diag]
  · simp

theorem cartan_symm {n : Nat} (Q : LoopFreeQuiver n) (i j : Fin n) :
    cartanMatrix Q i j = cartanMatrix Q j i := by
  unfold cartanMatrix
  rw [Q.adj_symm i j]
  split_ifs with h1 h2 h2 <;> first | rfl | (exact absurd h1.symm h2) | (exact absurd h2.symm h1)

theorem cmv {n : Nat} (Q : LoopFreeQuiver n) (v : Fin n → Int) (i : Fin n) :
    matVec (cartanMatrix Q) v i = 2 * v i - matVec (adjInt Q) v i := by
  rw [mv_eq, mv_eq]
  simp only [cartan_eq, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem quad_eq {n : Nat} (M : Fin n → Fin n → Int) (v : Fin n → Int) :
    quadForm M v = ∑ i, v i * matVec M v i := dot_eq _ _

end OMA.P_mo_47690

open OMA.S_mo_47690 OMA.P_mo_47690 in
theorem OMA.solution : type_of% @OMA.S_mo_47690.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n Q v w
    have hq : quadForm (cartanMatrix Q) v = 2 * dot v v - quadForm (adjInt Q) v := by
      rw [quad_eq, quad_eq, dot_eq]
      simp only [cmv, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun i _ => by ring)
    refine ⟨?_, ?_, fun k => ?_⟩
    · unfold repSpaceDim gaugeGroupDim nakajimaDim
      rw [hq]; ring
    · unfold nakajimaDim nakajimaWeight
      rw [quad_eq, dot_eq, dot_eq]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · set m := w k + matVec (adjInt Q) v k - v k - v k with hm
      have hv' : ∀ j, reflectDimVec Q k v w j = v j + if j = k then m else 0 := by
        intro j
        unfold reflectDimVec
        split_ifs with h
        · subst h; ring
        · ring
      have hmv : ∀ (M : Fin n → Fin n → Int) i,
          matVec M (reflectDimVec Q k v w) i = matVec M v i + M i k * m := by
        intro M i
        rw [mv_eq, mv_eq]
        simp only [hv', mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hmk : m = nakajimaWeight Q v w k := by
        unfold nakajimaWeight; rw [cmv, hm]; ring
      refine ⟨fun i => ?_, ?_⟩
      · have hmk' : m = w k - matVec (cartanMatrix Q) v k := by rw [hmk]; rfl
        unfold nakajimaWeight weylReflect
        rw [hmv]
        beta_reduce
        rw [hmk']
        ring
      · unfold nakajimaDim
        rw [quad_eq, quad_eq, dot_eq, dot_eq]
        simp only [hmv, hv']
        have e1 : ∑ i, (v i + if i = k then m else 0) * w i = ∑ i, v i * w i + m * w k := by
          simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
        have e2 : ∑ i, (v i + if i = k then m else 0) *
            (matVec (cartanMatrix Q) v i + cartanMatrix Q i k * m) =
            ∑ i, v i * matVec (cartanMatrix Q) v i + m * (∑ i, cartanMatrix Q k i * v i) +
              m * (matVec (cartanMatrix Q) v k + cartanMatrix Q k k * m) := by
          have e3 : ∑ i, v i * (cartanMatrix Q i k * m) = m * ∑ i, cartanMatrix Q k i * v i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [cartan_symm Q i k]; ring)
          simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [e3]
          ring
        rw [e1, e2, ← mv_eq]
        have hkk : cartanMatrix Q k k = 2 := by simp [cartanMatrix]
        rw [hkk]
        have : m = w k - matVec (cartanMatrix Q) v k := by rw [hmk]; rfl
        rw [this]; ring
  · intro n Q
    refine ⟨fun i j => cartan_symm Q j i, fun v1 v2 => ?_⟩
    rw [dot_eq, dot_eq]
    simp only [mv_eq, langlandsDual, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  · intro n Q
    have cLL : ∀ i j : Fin n, cartanMatrix (doubledCopyQuiver Q) (Fin.castAdd n i)
        (Fin.castAdd n j) = cartanMatrix Q i j := by
      intro i j
      have hi := i.isLt; have hj := j.isLt
      unfold cartanMatrix doubledCopyQuiver
      simp only [Fin.ext_iff, Fin.val_castAdd, dif_pos hi, dif_pos hj]
    have cRR : ∀ i j : Fin n, cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i)
        (Fin.natAdd n j) = cartanMatrix Q i j := by
      intro i j
      have hi : ¬ (n + i.val < n) := by omega
      have hj : ¬ (n + j.val < n) := by omega
      unfold cartanMatrix doubledCopyQuiver
      simp only [Fin.ext_iff, Fin.val_natAdd, dif_neg hi, dif_neg hj, Nat.add_sub_cancel_left,
        Nat.add_left_cancel_iff]
    have cLR : ∀ i j : Fin n, cartanMatrix (doubledCopyQuiver Q) (Fin.castAdd n i)
        (Fin.natAdd n j) = -(if i = j then 1 else 0) := by
      intro i j
      have hi := i.isLt
      have hj : ¬ (n + j.val < n) := by omega
      have hne : ¬ (i.val = n + j.val) := by omega
      unfold cartanMatrix doubledCopyQuiver
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, dif_pos hi, dif_neg hj, hne,
        if_false, Nat.add_sub_cancel_left]
      split_ifs <;> simp
    have cRL : ∀ i j : Fin n, cartanMatrix (doubledCopyQuiver Q) (Fin.natAdd n i)
        (Fin.castAdd n j) = -(if i = j then 1 else 0) := by
      intro i j
      have hj := j.isLt
      have hi : ¬ (n + i.val < n) := by omega
      have hne : ¬ (n + i.val = j.val) := by omega
      unfold cartanMatrix doubledCopyQuiver
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, dif_pos hj, dif_neg hi, hne,
        if_false, Nat.add_sub_cancel_left]
      split_ifs <;> simp
    have sL : ∀ i : Fin n, swapIdx (Fin.castAdd n i) = Fin.natAdd n i := by
      intro i
      have hi := i.isLt
      apply Fin.ext
      simp only [swapIdx, Fin.val_castAdd, dif_pos hi, Fin.val_natAdd]
      omega
    have sR : ∀ i : Fin n, swapIdx (Fin.natAdd n i) = Fin.castAdd n i := by
      intro i
      have hi : ¬ (n + i.val < n) := by omega
      apply Fin.ext
      simp only [swapIdx, Fin.val_natAdd, dif_neg hi, Fin.val_castAdd]
      omega
    refine ⟨fun i j => ?_, fun v w => ?_⟩
    · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp only [sL, sR, cLL, cRR, cLR, cRL] <;>
        split_ifs <;> simp_all
    · have jL : ∀ i : Fin n, joinVec v w (Fin.castAdd n i) = v i := by
        intro i
        simp [joinVec]
      have jR : ∀ i : Fin n, joinVec v w (Fin.natAdd n i) = w i := by
        intro i
        simp [joinVec]
      unfold nakajimaDim
      simp only [quad_eq, dot_eq, mv_eq, Fin.sum_univ_add, jL, jR, cLL, cRR, cLR, cRL,
        neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, mul_add, Finset.sum_add_distrib, mul_neg]
      have : ∑ i, w i * v i = ∑ i, v i * w i := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      linarith
  · refine ⟨by decide +kernel, fun x hx => ?_, by decide +kernel, fun i => ?_,
      by decide +kernel, by decide +kernel⟩
    · have e : quadForm (cartanMatrix (doubledCopyQuiver quiverA1)) x =
          2 * x 0 * x 0 - 2 * x 0 * x 1 + 2 * x 1 * x 1 := by
        rw [quad_eq]
        simp [Fin.sum_univ_two, mv_eq, cartanMatrix, doubledCopyQuiver, quiverA1]
        ring
      rw [e]
      obtain ⟨i, hi⟩ := hx
      have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      rcases this with h | h
      · have := mul_self_pos.mpr h; nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
      · have := mul_self_pos.mpr h; nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
    · revert i; decide +kernel
