import OMAStatements.S_mo_366916

namespace OMA.P_mo_366916
open OMA.S_mo_366916 Filter Topology

lemma slope_lim (g : (Fin 5 → ℂ) → ℂ) (hg0 : g 0 = 0) (hg : DifferentiableAt ℂ g 0)
    (v : Fin 5 → ℂ) :
    Tendsto (fun t : ℂ => g (t • v) / t) (𝓝[≠] 0) (𝓝 (fderiv ℂ g 0 v)) := by
  have h1 : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
  have hg' : HasFDerivAt g (fderiv ℂ g 0) ((0 : ℂ) • v) := by
    rw [zero_smul]; exact hg.hasFDerivAt
  have h2 := hg'.comp_hasDerivAt (0 : ℂ) h1
  rw [hasDerivAt_iff_tendsto_slope] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [slope_def_field, hg0]

lemma quad_eq (g h : (Fin 5 → ℂ) → ℂ) (hg0 : g 0 = 0) (hh0 : h 0 = 0)
    (hg : DifferentiableAt ℂ g 0) (hh : DifferentiableAt ℂ h 0)
    (hev : ∀ᶠ p in 𝓝 0, chartProjection p = g p * h p) (v : Fin 5 → ℂ) :
    v 3 ^ 2 + v 2 * v 0 = fderiv ℂ g 0 v * fderiv ℂ h 0 v := by
  have hA : Tendsto (fun t : ℂ => chartProjection (t • v) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (fderiv ℂ g 0 v * fderiv ℂ h 0 v)) := by
    refine ((slope_lim g hg0 hg v).mul (slope_lim h hh0 hh v)).congr' ?_
    have hc : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 ((0 : ℂ) • v)) :=
        tendsto_id.smul_const v
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [hc.eventually hev, self_mem_nhdsWithin] with t ht ht0
    rw [ht]
    have : t ≠ 0 := ht0
    field_simp
  have hB : Tendsto (fun t : ℂ => chartProjection (t • v) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (v 3 ^ 2 + v 2 * v 0)) := by
    have h0 : Tendsto (fun t : ℂ => v 3 ^ 2 + v 2 * v 0 + t * (v 4 ^ 2 * v 0)) (𝓝 0)
        (𝓝 (v 3 ^ 2 + v 2 * v 0 + 0 * (v 4 ^ 2 * v 0))) :=
      ((continuous_const.add (continuous_id.mul continuous_const))).tendsto 0
    rw [zero_mul, add_zero] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≠ 0 := ht
    simp only [chartProjection, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  exact tendsto_nhds_unique hB hA

lemma no_fact : ¬ HasNodalFactorization (chartProjection (R := ℂ)) := by
  rintro ⟨g, h, hg0, hh0, hg, hh, hev⟩
  have key := quad_eq g h hg0 hh0 hg hh hev
  set L1 := fderiv ℂ g 0
  set L2 := fderiv ℂ h 0
  have e0 : (0 : ℂ) = L1 (Pi.single 0 1) * L2 (Pi.single 0 1) := by
    simpa using key (Pi.single 0 1)
  have e2 : (0 : ℂ) = L1 (Pi.single 2 1) * L2 (Pi.single 2 1) := by
    simpa using key (Pi.single 2 1)
  have e3 : (1 : ℂ) = L1 (Pi.single 3 1) * L2 (Pi.single 3 1) := by
    simpa using key (Pi.single 3 1)
  have e02 : (1 : ℂ) = (L1 (Pi.single 0 1) + L1 (Pi.single 2 1)) *
      (L2 (Pi.single 0 1) + L2 (Pi.single 2 1)) := by
    have := key (Pi.single 0 1 + Pi.single 2 1)
    rw [map_add, map_add] at this
    simpa [Pi.single_apply] using this
  have e03 : (1 : ℂ) = (L1 (Pi.single 0 1) + L1 (Pi.single 3 1)) *
      (L2 (Pi.single 0 1) + L2 (Pi.single 3 1)) := by
    have := key (Pi.single 0 1 + Pi.single 3 1)
    rw [map_add, map_add] at this
    simpa [Pi.single_apply] using this
  rcases mul_eq_zero.1 e0.symm with ha | hb
  · rw [ha] at e02 e03
    have hb2 : L2 (Pi.single 2 1) = 0 := by
      rcases mul_eq_zero.1 e2.symm with h' | h'
      · rw [h'] at e02; simp at e02
      · exact h'
    rw [hb2] at e02
    have hb0 : L2 (Pi.single 0 1) ≠ 0 := by
      intro h'; rw [h'] at e02; simp at e02
    have ha2 : L1 (Pi.single 2 1) ≠ 0 := by
      intro h'; rw [h'] at e02; simp at e02
    have ha3 : L1 (Pi.single 3 1) = 0 := by
      have : L1 (Pi.single 3 1) * L2 (Pi.single 0 1) = 0 := by linear_combination -e03 + e3
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · exact absurd h' hb0
    rw [ha3] at e3; simp at e3
  · rw [hb] at e02 e03
    have ha2 : L1 (Pi.single 2 1) = 0 := by
      rcases mul_eq_zero.1 e2.symm with h' | h'
      · exact h'
      · rw [h'] at e02; simp at e02
    rw [ha2] at e02
    have ha0 : L1 (Pi.single 0 1) ≠ 0 := by
      intro h'; rw [h'] at e02; simp at e02
    have hb3 : L2 (Pi.single 3 1) = 0 := by
      have : L1 (Pi.single 0 1) * L2 (Pi.single 3 1) = 0 := by linear_combination -e03 + e3
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' ha0
      · exact h'
    rw [hb3] at e3; simp at e3

lemma deriv0 : HasFDerivAt (chartProjection (R := ℂ)) (0 : (Fin 5 → ℂ) →L[ℂ] ℂ) 0 := by
  have hf : (chartProjection (R := ℂ)) = fun p => p 3 * p 3 + (p 2 + p 4 * p 4) * p 0 := by
    funext p; simp [chartProjection]; ring
  rw [hf]
  have h := fun i : Fin 5 => hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : Fin 5 => ℂ) i (0 : Fin 5 → ℂ)
  have := ((h 3).mul (h 3)).add (((h 2).add ((h 4).mul (h 4))).mul (h 0))
  exact this.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)

end OMA.P_mo_366916

theorem OMA.solution : type_of% @OMA.S_mo_366916.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_366916.deriv0, OMA.P_mo_366916.no_fact⟩
  · intro x hx
    have h0 := hx (Pi.single 1 1)
    have h1 := hx (Pi.single 0 1)
    have h2 := hx (Pi.single 2 1)
    simp [OMA.S_mo_366916.lefschetzQuadratic, Pi.single_apply] at h0 h1 h2
    funext i
    fin_cases i
    · simpa using (by linear_combination h0 : x 0 = 0)
    · simpa using (by linear_combination h1 : x 1 = 0)
    · simp
      have : 2 * x 2 = 0 := by linear_combination h2
      simpa using this
  · intro R _ p b t
    simp only [OMA.S_mo_366916.chartLiesInFiber, OMA.S_mo_366916.chartProjection,
      QuadraticAlgebra.ext_iff, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination h2, by linear_combination -h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linear_combination -h2, by linear_combination h1⟩
  · simp [OMA.S_mo_366916.chartProjection]
