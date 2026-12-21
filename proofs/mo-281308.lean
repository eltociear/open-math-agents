import OMAStatements.S_mo_281308
namespace OMA.P_mo_281308
open Matrix OMA.S_mo_281308

theorem trace_filtered {n : ℕ} {K : Type} [Field K] (w : Fin n → ℕ)
    (F J : Matrix (Fin n) (Fin n) K) (hF : filtered w F) (hJ : filtered w J) :
    (F * J).trace = (graded w F * graded w J).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, graded, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : w k = w m
  · simp [h]
  · rcases lt_or_gt_of_ne h with h' | h'
    · simp [h, Ne.symm h, hJ m k h']
    · simp [h, Ne.symm h, hF k m h']

end OMA.P_mo_281308

open Matrix OMA.S_mo_281308 OMA.P_mo_281308 in
/-- Traces of block-triangular products see only diagonal blocks; the average P of ρ is a
projection onto the fixed space commuting into it, so tr(gr F · P) = trace on invariants. -/
theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  intro K I _ _ _ _ n w F J ρ hF hJ hρ hN
  have hfix : ∀ v ∈ fixedSpace ρ, (graded w F).mulVecLin v ∈ fixedSpace ρ := by
    intro v hv i
    have hv' : ∀ i, ρ i *ᵥ v = v := hv
    obtain ⟨j, hj⟩ := hN i
    change ρ i *ᵥ (graded w F *ᵥ v) = graded w F *ᵥ v
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hv' j]
  have htr : ∀ i, (F * J i).trace = (graded w F * ρ i).trace := fun i => by
    rw [trace_filtered w F (J i) hF (hJ i), hρ i]
  have hcard : (Fintype.card I : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨hfix, ?_⟩
  intro ss
  let P : Matrix (Fin n) (Fin n) K := (Fintype.card I : K)⁻¹ • ∑ i, ρ i
  have hPfix : ∀ x, P *ᵥ x ∈ fixedSpace ρ := by
    intro x j
    change ρ j *ᵥ (P *ᵥ x) = P *ᵥ x
    rw [mulVec_mulVec]
    congr 1
    simp only [P, Matrix.mul_smul, Finset.mul_sum, ← map_mul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft j) (fun i => ρ i)
  have hPid : ∀ v ∈ fixedSpace ρ, P *ᵥ v = v := by
    intro v hv
    have hv' : ∀ i, ρ i *ᵥ v = v := hv
    simp only [P, smul_mulVec, sum_mulVec, hv', Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  let A := (graded w F).mulVecLin.restrict hfix
  let π := LinearMap.codRestrict (fixedSpace ρ) P.mulVecLin hPfix
  have hcomp : (fixedSpace ρ).subtype ∘ₗ (A ∘ₗ π) = (graded w F * P).mulVecLin := by
    refine LinearMap.ext fun x => ?_
    change graded w F *ᵥ (P *ᵥ x) = (graded w F * P) *ᵥ x
    rw [mulVec_mulVec]
  have hπι : π ∘ₗ (fixedSpace ρ).subtype = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (hPid v v.2)
  have key : LinearMap.trace K _ A = (graded w F * P).trace := by
    rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_apply', ← hcomp, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, hπι, LinearMap.comp_id]
  have hss : ss = (Fintype.card I : K)⁻¹ * ∑ i, (F * J i).trace := by
    have e : ss = (graded w F * P).trace := key
    rw [e]
    simp only [P, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum,
      smul_eq_mul, htr]
  refine ⟨hss, htr, ?_⟩
  intro h1
  have hG : ∀ i, (F * J i).trace = (graded w F).trace := fun i => by
    rw [htr, h1, Matrix.mul_one]
  have hGF : (graded w F).trace = F.trace := by
    simp [Matrix.trace, graded]
  have hssG : ss = (graded w F).trace := by
    rw [hss]
    simp only [hG, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  exact ⟨hssG.trans hGF, fun i => (hG i).trans hssG.symm⟩
