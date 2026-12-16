import OMAStatements.S_mo_136963

open MeasureTheory Set Filter

namespace OMA.P_mo_136963
open OMA.S_mo_136963

lemma sep_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {T : ℝ} (φ : TimeTest T) (v : V) :
    (separatedTest φ v : ℝ → V) =ᵐ[timeMeasure T] fun t => φ.toFun t • v := by
  have hφ : MemLp φ.toFun 2 (timeMeasure T) :=
    φ.smooth.continuous.memLp_of_hasCompactSupport φ.compact
  have h1 := ((ContinuousLinearMap.lsmul ℝ ℝ).flip v : ℝ →L[ℝ] V).coeFn_compLp (hφ.toLp φ.toFun)
  have h2 := hφ.coeFn_toLp
  filter_upwards [h1, h2] with t ht1 ht2
  simp only [separatedTest] at *
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply, ht1, ht2]
  simp

end OMA.P_mo_136963

open OMA.P_mo_136963 in
/-- Take g = f - 𝒜u; testing the weak-derivative identity at v reduces, by pulling the inner product inside the integral and the a.e. form of φ·v, to the scalar formulation. -/
theorem OMA.solution : type_of% @OMA.S_mo_136963.main := by
  intro V H _ _ _ _ _ _ T hT i hi hd A u f u₀ ⟨hS, hinit⟩
  refine ⟨⟨f - A.onTime u, ?_, sub_add_cancel _ _⟩, hinit⟩
  intro φ
  ext v
  have h := hS v φ
  have hu : Integrable (fun t => i (u t)) (OMA.S_mo_136963.timeMeasure T) :=
    i.integrable_comp ((Lp.memLp u).integrable (by norm_num))
  have hd' : Continuous (deriv φ.toFun) :=
    φ.smooth.continuous_deriv (by simp)
  have hds : HasCompactSupport (deriv φ.toFun) := φ.compact.deriv
  obtain ⟨C, hC⟩ := hd'.bounded_above_of_compact_support hds
  have hint : Integrable (fun t => deriv φ.toFun t • i (u t)) (OMA.S_mo_136963.timeMeasure T) :=
    hu.bdd_smul C hd'.aestronglyMeasurable (Eventually.of_forall hC)
  have e1 : inner ℝ (∫ t, deriv φ.toFun t • i (u t) ∂OMA.S_mo_136963.timeMeasure T) (i v) =
      ∫ t, deriv φ.toFun t * inner ℝ (i (u t)) (i v) ∂OMA.S_mo_136963.timeMeasure T := by
    rw [real_inner_comm, ← integral_inner hint]
    congr 1; funext t
    rw [real_inner_comm, real_inner_smul_left]
  have e2 : A.onTime u (OMA.S_mo_136963.separatedTest φ v) =
      ∫ t, φ.toFun t * A.atTime t (u t) v ∂OMA.S_mo_136963.timeMeasure T := by
    rw [A.pairing]
    apply integral_congr_ae
    filter_upwards [sep_ae φ v] with t ht
    rw [ht, map_smul, smul_eq_mul]
  simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply, sub_apply]
  rw [e1, e2]
  linarith
