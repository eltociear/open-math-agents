import OMAStatements.S_mo_59448
import Mathlib

namespace OMA.P_mo_59448

theorem part1 (H ι : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Submodule ℝ H) (A : D →ₗ[ℝ] H) (T : H →ₗ[ℝ] H)
    (hTD : ∀ x : H, T x ∈ D) (hinj : Function.Injective T)
    (hA : ∀ x : H, A ⟨T x, hTD x⟩ = x) (e : ι → H) (μ : ι → ℝ)
    (he : ∀ i, e i ≠ 0) (hT : ∀ i : ι, T (e i) = μ i • e i) (i : ι) :
    μ i ≠ 0 ∧ ∃ (hi : e i ∈ D), A ⟨e i, hi⟩ = (μ i)⁻¹ • e i := by
  have hμ : μ i ≠ 0 := by
    intro h0
    have h1 : T (e i) = 0 := by rw [hT, h0, zero_smul]
    exact he i (hinj (h1.trans (map_zero T).symm))
  have heq : T ((μ i)⁻¹ • e i) = e i := by
    rw [map_smul, hT, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hi : e i ∈ D := by
    have h2 := hTD ((μ i)⁻¹ • e i)
    rwa [heq] at h2
  refine ⟨hμ, hi, ?_⟩
  have h2 : (⟨e i, hi⟩ : D) = ⟨T ((μ i)⁻¹ • e i), hTD _⟩ := Subtype.ext heq.symm
  rw [h2, hA]

end OMA.P_mo_59448

/-- an eigenvector of `T` with eigenvalue `μ ≠ 0` is an eigenvector of its left inverse with eigenvalue `μ⁻¹`; spectral theorem in finite dimension -/
theorem OMA.solution : type_of% @OMA.S_mo_59448.main := by
  refine ⟨?_, ?_⟩
  · intro H ι _ _ D A T hTD hinj hA e μ he hT i
    exact OMA.P_mo_59448.part1 H ι D A T hTD hinj hA e μ (fun j => he.ne_zero j) hT i
  · intro E _ _ _ n D A T hTD hn hsym hinj hA
    have hT : ∀ i : Fin n, T (hsym.eigenvectorBasis hn i) =
        (hsym.eigenvalues hn i) • hsym.eigenvectorBasis hn i := fun i => by
      simpa using hsym.apply_eigenvectorBasis hn i
    refine ⟨hsym.eigenvectorBasis hn, fun i => (hsym.eigenvalues hn i)⁻¹, fun i => ?_⟩
    exact (OMA.P_mo_59448.part1 E (Fin n) D A T hTD hinj hA (hsym.eigenvectorBasis hn)
      (fun i => hsym.eigenvalues hn i)
      (fun j => (hsym.eigenvectorBasis hn).orthonormal.ne_zero j) hT i).2
