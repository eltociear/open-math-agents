import OMAStatements.S_mo_128153
import Mathlib

namespace OMA.P_mo_128153

open OMA.S_mo_128153

lemma d2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (H : E → ℝ)
    (hH : ContDiff ℝ 2 H) (v : E) (x : E) :
    HasFDerivAt (fun y => fderiv ℝ H y v) ((fderiv ℝ (fderiv ℝ H) x).flip v) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ H) x :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)).differentiableAt
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  simpa using this

lemma decomp {n : ℕ} (L : ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ℝ) (q p : Fin n → ℝ) :
    L (q, p) = ∑ i, (q i * L ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ)) +
      p i * L ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ))) := by
  have h : (q, p) = ∑ i, (q i • ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ)) +
      p i • ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ))) := by
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  simp only [map_add, map_smul, smul_eq_mul]

end OMA.P_mo_128153

open OMA.S_mo_128153 OMA.P_mo_128153 in
/-- Expand dH on the coordinate basis so the Hamiltonian field pairs to zero termwise; divergence terms cancel by Schwarz symmetry of the second derivative. -/
theorem OMA.solution : type_of% @OMA.S_mo_128153.main := by
  intro n H hH z
  constructor
  · rw [show hamVec H z = ((fun i => dP i H z), (fun i => -dQ i H z)) from rfl, decomp]
    apply Finset.sum_eq_zero
    intro i _
    simp only [dP, dQ]
    ring
  · apply Finset.sum_eq_zero
    intro i _
    have a1 := (d2 H hH ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ)) z).fderiv
    have a2 : fderiv ℝ (fun w => -fderiv ℝ H w ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ))) z =
        -((fderiv ℝ (fderiv ℝ H) z).flip ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ))) :=
      ((d2 H hH ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ)) z).neg).fderiv
    have hs := ((hH.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq
      ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ))
      ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ))
    show fderiv ℝ (fun w => fderiv ℝ H w ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ))) z
        ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ)) +
      fderiv ℝ (fun w => -fderiv ℝ H w ((Pi.single i (1:ℝ) : Fin n → ℝ), (0 : Fin n → ℝ))) z
        ((0 : Fin n → ℝ), (Pi.single i (1:ℝ) : Fin n → ℝ)) = 0
    rw [a1, a2]
    simp only [ContinuousLinearMap.flip_apply, neg_apply]
    rw [hs]
    ring
