import OMAStatements.S_mo_161039

open MeasureTheory

/-- Polar coordinates: push the Gaussian density through `homeomorphUnitSphereProd`, which sends
volume to `toSphere × volumeIoiPow (n-1)`, then expand `‖r u - m‖²`. -/
theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro n hn m σ hσ S hS
  haveI : NeZero n := ⟨hn.ne'⟩
  set c : ℝ := (2 * Real.pi * σ) ^ (-(n : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  set ρ : EuclideanSpace ℝ (Fin n) → ENNReal :=
    fun x => ENNReal.ofReal (c * Real.exp (-‖x - m‖ ^ 2 / (2 * σ))) with hρ
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ≠ 0 ∧ ∃ u ∈ S, (u : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x} with hA
  have hρm : Measurable ρ := by
    apply ENNReal.measurable_ofReal.comp
    fun_prop
  have hAm : MeasurableSet A := by
    have h1 : A = ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∩
        (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹ • x) ⁻¹'
          (Subtype.val '' S) := by
      ext x; simp [hA, and_comm]
    rw [h1]
    refine (measurableSet_singleton _).compl.inter ?_
    refine (measurable_norm.inv.smul measurable_id) ?_
    exact MeasurableSet.subtype_image Metric.isClosed_sphere.measurableSet hS
  rw [withDensity_apply' _ A]
  change ∫⁻ x in A, ρ x = _
  rw [← lintegral_indicator hAm]
  rw [show ∫⁻ a, A.indicator ρ a = ∫⁻ a in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), A.indicator ρ a by
    rw [MeasureTheory.restrict_compl_singleton]]
  rw [← lintegral_subtype_comap (measurableSet_singleton _).compl]
  set h := homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n))
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  let G : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Set.Ioi (0 : ℝ)) → ENNReal :=
    (S ×ˢ Set.univ).indicator (fun p => ρ ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin n))))
  have hG : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))), A.indicator ρ x = G (h x) := by
    intro x
    have hx0 : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := x.2
    have hn0 : ‖(x : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have e1 : ((h x).1 : EuclideanSpace ℝ (Fin n)) = ‖(x : EuclideanSpace ℝ (Fin n))‖⁻¹ • x := by
      simp [h]
    have e2 : ((h x).2 : ℝ) = ‖(x : EuclideanSpace ℝ (Fin n))‖ := by simp [h]
    have e3 : ((h x).2 : ℝ) • ((h x).1 : EuclideanSpace ℝ (Fin n)) = x := by
      rw [e1, e2, smul_smul, mul_inv_cancel₀ hn0, one_smul]
    have hmem : (x : EuclideanSpace ℝ (Fin n)) ∈ A ↔ h x ∈ S ×ˢ (Set.univ : Set (Set.Ioi (0:ℝ))) := by
      simp only [hA, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ, and_true]
      constructor
      · rintro ⟨_, u, hu, hu'⟩
        have : (h x).1 = u := Subtype.ext (by rw [e1, hu'])
        rw [this]; exact hu
      · intro hS'
        exact ⟨hx0, (h x).1, hS', e1⟩
    simp only [G]
    by_cases hxA : (x : EuclideanSpace ℝ (Fin n)) ∈ A
    · rw [Set.indicator_of_mem hxA, Set.indicator_of_mem (hmem.mp hxA)]
      simp only [e3]
    · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem (fun h' => hxA (hmem.mpr h'))]
  simp_rw [hG]
  rw [hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) G]
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ (hS.prod MeasurableSet.univ)
    exact hρm.comp (by fun_prop)
  rw [lintegral_prod G hGm.aemeasurable]
  have hout : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫⁻ r, G (u, r) ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1)) =
        S.indicator (fun u => ∫⁻ r, ρ ((r : ℝ) • (u : EuclideanSpace ℝ (Fin n)))
          ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1))) u := by
    intro u
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu]
      congr 1; ext r
      simp [G, Set.indicator_of_mem, hu]
    · rw [Set.indicator_of_notMem hu]
      simp [G, Set.indicator_of_notMem, hu]
  simp_rw [hout]
  rw [lintegral_indicator hS]
  refine setLIntegral_congr_fun hS fun u _ => ?_
  have hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  simp only [finrank_euclideanSpace_fin, Measure.volumeIoiPow]
  have hgm : Measurable (fun r : Set.Ioi (0:ℝ) => ρ ((r : ℝ) • (u : EuclideanSpace ℝ (Fin n)))) :=
    hρm.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hgm]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ (n - 1)) *
      ρ (r • (u : EuclideanSpace ℝ (Fin n)))),
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  simp only [hρ]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n)) - m‖ ^ 2 =
      r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n)) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, inner_smul_left,
      real_inner_comm]
    simp; ring
  rw [hnorm, show -(r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n)) + ‖m‖ ^ 2) / (2 * σ) =
      -‖m‖ ^ 2 / (2 * σ) + -(r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n))) / (2 * σ) by
      ring, Real.exp_add]
  ring
