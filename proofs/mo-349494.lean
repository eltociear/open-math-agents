import OMAStatements.S_mo_349494
import Mathlib

namespace OMA.P_mo_349494
open OMA.S_mo_349494

variable {R C : Type} [CommRing R] [Fintype C] [PartialOrder C]

omit [Fintype C] in
theorem transfer_comp (L : LocalCoefficients R C) {t u s : C} (h1 : t ≤ u) (h2 : u ≤ s)
    (y : L.sections s) :
    sectionTransfer L u t (sectionTransfer L s u y) = sectionTransfer L s t y := by
  unfold sectionTransfer
  rw [dif_pos h1, dif_pos h2, dif_pos (h1.trans h2), ← L.restriction_trans h1 h2]
  rfl

theorem term_eq (K : CellularIncidence C) (L : LocalCoefficients R C) (n : ℕ)
    (s : Cells K.dim (n + 2)) (u : Cells K.dim (n + 1)) (t : Cells K.dim n)
    (y : L.sections s.val) :
    K.sign n u t • sectionTransfer L u.val t.val (K.sign (n + 1) s u • sectionTransfer L s.val u.val y)
      = (K.sign n u t * K.sign (n + 1) s u) • sectionTransfer L s.val t.val y := by
  by_cases h1 : t.val ≤ u.val
  · by_cases h2 : u.val ≤ s.val
    · rw [map_zsmul, transfer_comp L h1 h2, smul_smul]
    · rw [K.nonface (n + 1) s u h2]; simp
  · rw [K.nonface n u t h1]; simp

theorem bd_sq (K : CellularIncidence C) (L : LocalCoefficients R C) (n : ℕ) :
    (sectionBoundary K L n).comp (sectionBoundary K L (n + 1)) = 0 := by
  apply LinearMap.ext; intro x; funext t
  simp only [LinearMap.comp_apply, cellularBoundary, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    Pi.zero_apply, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [term_eq, ← Finset.sum_smul, K.cancellation, zero_smul]

theorem eval_comm (K : CellularIncidence C) (L : LocalCoefficients R C) (P : PointFibers L)
    (p : ∀ c, P.points c) (n : ℕ) :
    (stratumEval K P p n).toLinearMap.comp (sectionBoundary K L n) =
      (pointBoundary K P p n).comp (stratumEval K P p (n + 1)).toLinearMap := by
  apply LinearMap.ext; intro x; funext t
  simp only [LinearMap.comp_apply, cellularBoundary, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, LinearEquiv.coe_coe]
  have e1 : ∀ m (y : StratumSections K L m) c, stratumEval K P p m y c = P.eval c.val (p c.val) (y c) :=
    fun _ _ _ => rfl
  simp only [e1, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  unfold sectionTransfer pointTransfer closedEval
  by_cases h : t.val ≤ s.val
  · rw [dif_pos h, dif_pos h, L.restriction_refl]
    simp
  · rw [dif_neg h, dif_neg h]; simp

end OMA.P_mo_349494

open OMA.P_mo_349494 OMA.S_mo_349494 in
/-- d² = 0 since inverse restrictions compose and incidence signs cancel; evaluation commutes
termwise via restriction_refl; on the integer line cycles are constants, and a finitely
supported constant on ℤ is zero. -/
theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  refine ⟨bd_sq K L, eval_comm K L, fun f => ⟨fun h => ⟨f 0, fun i => ?_⟩, ?_⟩, ?_⟩
  · have key : ∀ k : ℕ, f k = f 0 ∧ f (-(k : ℤ)) = f 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := h ((k : ℤ) + 1)
        have h2 := h (-(k : ℤ))
        unfold lineBoundary at h1 h2
        simp only [add_sub_cancel_right, sub_eq_zero] at h1 h2
        refine ⟨by push_cast; rw [← h1, ih.1], ?_⟩
        rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring, h2, ih.2]
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · exact (key k).1
    · exact (key k).2
  · rintro ⟨a, ha⟩ i; unfold lineBoundary; rw [ha, ha, sub_self]
  · intro f hf h
    obtain ⟨a, ha⟩ : ∃ a : R, ∀ i, f i = a := by
      refine ⟨f 0, fun i => ?_⟩
      have key : ∀ k : ℕ, f k = f 0 ∧ f (-(k : ℤ)) = f 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have h1 := h ((k : ℤ) + 1)
          have h2 := h (-(k : ℤ))
          unfold lineBoundary at h1 h2
          simp only [add_sub_cancel_right, sub_eq_zero] at h1 h2
          refine ⟨by push_cast; rw [← h1, ih.1], ?_⟩
          rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by push_cast; ring, h2, ih.2]
      obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
      · exact (key k).1
      · exact (key k).2
    funext i
    by_contra hne
    have : Function.support f = Set.univ := by
      ext j; simp only [Function.mem_support, Set.mem_univ, iff_true]
      rw [ha j]; rw [ha i] at hne; exact hne
    rw [this] at hf
    exact Set.infinite_univ hf
