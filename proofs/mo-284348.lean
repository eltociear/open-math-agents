import OMAStatements.S_mo_284348
import Mathlib
namespace OMA.P_mo_284348

theorem mat (n : ℕ) (hn : n ≤ 2) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.det ≠ 0) :
    (∀ t : ℂ, (1 - t • A).det = 1 - A.trace * t + (if n = 2 then A.det else 0) * t ^ 2) ∧
      (n = 0 → A.trace = 0) ∧ (n = 1 → A.trace ≠ 0) := by
  interval_cases n
  · simp [Matrix.trace]
  · refine ⟨fun t => ?_, by simp, fun _ => ?_⟩
    · simp [Matrix.trace_fin_one]; ring
    · rw [Matrix.trace_fin_one]; rwa [Matrix.det_fin_one] at hA
  · refine ⟨fun t => ?_, by simp, by simp⟩
    simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring
end OMA.P_mo_284348

open OMA.S_mo_284348 in
/-- F preserves the inertia-fixed kernel of N (by the conjugation relations), so restricts to an automorphism T of this ≤2-dimensional space; det(1 - tA) is computed for 0×0, 1×1, 2×2 matrices, and n = 2 iff the subspace is everything. -/
theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ hV ι I N F hI hN
  obtain ⟨c, hc⟩ := hN
  have hF : ∀ x ∈ fixedKernel I N, F x ∈ fixedKernel I N := by
    intro x hx
    refine ⟨by rw [hc, hx.1, map_zero, smul_zero], fun i => ?_⟩
    obtain ⟨j, hj⟩ := hI i
    rw [hj, hx.2 j]
  let f : fixedKernel I N →ₗ[ℂ] fixedKernel I N := F.toLinearMap.restrict hF
  have finj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact F.injective (congrArg Subtype.val h)
  have fbij : Function.Bijective f := ⟨finj, LinearMap.injective_iff_surjective.mp finj⟩
  refine ⟨LinearEquiv.ofBijective f fbij, fun x => rfl, fun n b => ?_⟩
  intro A
  have hn : Module.finrank ℂ (fixedKernel I N) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hle : n ≤ 2 := hn ▸ hV ▸ Submodule.finrank_le _
  have hdet : A.det ≠ 0 := by
    simp only [A, LinearMap.det_toMatrix]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  obtain ⟨h1, h2, h3⟩ := OMA.P_mo_284348.mat n hle A hdet
  refine ⟨hle, ?_, hdet, h1, h2, h3⟩
  constructor
  · intro h2
    have htop : fixedKernel I N = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hn, hV, h2])
    refine ⟨LinearMap.ext fun x => ?_, fun i => LinearMap.ext fun x => ?_⟩
    · have : x ∈ fixedKernel I N := htop ▸ Submodule.mem_top
      exact this.1
    · have : x ∈ fixedKernel I N := htop ▸ Submodule.mem_top
      exact this.2 i
  · rintro ⟨hN0, hI0⟩
    have htop : fixedKernel I N = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact ⟨by rw [hN0]; rfl, fun i => by rw [hI0 i]; rfl⟩
    rw [← hn, htop, finrank_top, hV]
