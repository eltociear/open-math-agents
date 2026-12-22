import OMAStatements.S_mo_297180

namespace OMA.P_mo_297180

open Complex Filter Topology

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma re_inner_I (u v : E) :
    RCLike.re (inner ℂ v (Complex.I • u)) = OMA.S_mo_297180.kahlerForm u v := by
  rw [RCLike.re_to_complex]
  simp only [OMA.S_mo_297180.kahlerForm, OMA.S_mo_297180.metric, inner_smul_left,
    inner_smul_right]
  simp [Complex.mul_re]
  rw [← inner_conj_symm u v, Complex.conj_im]

lemma norm_I_smul (u : E) : ‖Complex.I • u‖ = ‖u‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

lemma part2 (u v : E) :
    OMA.S_mo_297180.kahlerForm u v ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 ∧
    (OMA.S_mo_297180.kahlerForm u v = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 ↔ v = Complex.I • u) ∧
    -((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) ≤ OMA.S_mo_297180.kahlerForm u v ∧
    (OMA.S_mo_297180.kahlerForm u v = -((‖u‖ ^ 2 + ‖v‖ ^ 2) / 2) ↔
      v = -(Complex.I • u)) := by
  have hs := norm_sub_sq (𝕜 := ℂ) v (Complex.I • u)
  have ha := norm_add_sq (𝕜 := ℂ) v (Complex.I • u)
  rw [re_inner_I, norm_I_smul] at hs ha
  have h1 := sq_nonneg ‖v - Complex.I • u‖
  have h2 := sq_nonneg ‖v + Complex.I • u‖
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : ‖v - Complex.I • u‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  · rw [h, sub_self, norm_zero] at hs
    rw [h, norm_I_smul] at *
    linarith
  · have : ‖v + Complex.I • u‖ ^ 2 = 0 := by linarith
    exact eq_neg_iff_add_eq_zero.mpr (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
  · rw [h, neg_add_cancel, norm_zero] at ha
    rw [h, norm_neg, norm_I_smul] at *
    linarith

lemma conf_of_cr (a : E) :
    ‖a‖ = ‖Complex.I • a‖ ∧ OMA.S_mo_297180.metric a (Complex.I • a) = 0 := by
  refine ⟨(norm_I_smul a).symm, ?_⟩
  simp only [OMA.S_mo_297180.metric, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re]
  norm_cast

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy–Riemann: an ℝ-derivative with `L I = I • L 1` is ℂ-linear. -/
lemma cr {φ : ℂ → F} {z : ℂ} {L : ℂ →L[ℝ] F} (h : HasFDerivAt φ L z)
    (hI : L Complex.I = Complex.I • L 1) : DifferentiableAt ℂ φ z := by
  let g' : ℂ →L[ℂ] F := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)
  have H : g'.restrictScalars ℝ = L := by
    ext w
    have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    simp only [ContinuousLinearMap.coe_restrictScalars', g',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
    conv_rhs => rw [hw]
    rw [map_add, map_smul, map_smul, hI]
    conv_lhs => rw [hw]
    rw [add_smul, smul_assoc, smul_assoc, one_smul]
  exact (hasFDerivAt_of_restrictScalars ℝ h H).differentiableAt

lemma cp_of_holo {φ : ℂ → F} {z : ℂ} (h : DifferentiableAt ℂ φ z) :
    fderiv ℝ φ z Complex.I = Complex.I • fderiv ℝ φ z 1 := by
  rw [h.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [← map_smul, smul_eq_mul, mul_one]

end

lemma pm (a b : ℂ) (h1 : ‖a‖ = ‖b‖) (h2 : (inner ℂ a b).re = 0) :
    b = Complex.I * a ∨ b = -(Complex.I * a) := by
  have h2' : a.re * b.re + a.im * b.im = 0 := by
    have := h2
    simp [RCLike.inner_apply', Complex.mul_re] at this
    linear_combination this
  have h1' : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    have := congrArg (· ^ 2) h1
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    linear_combination this
  have key : ‖b - Complex.I * a‖ ^ 2 * ‖b + Complex.I * a‖ ^ 2 = 0 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im]
    linear_combination (4 * (a.re * b.re + a.im * b.im)) * h2' +
      (a.re ^ 2 + a.im ^ 2 - (b.re ^ 2 + b.im ^ 2)) * h1'
  rcases mul_eq_zero.mp key with h | h
  · left
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))
  · right
    exact eq_neg_iff_add_eq_zero.mpr (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))

noncomputable def Lz : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun := OMA.S_mo_297180.zzbar
  map_add' x y := by ext i; fin_cases i <;> simp [OMA.S_mo_297180.zzbar]
  map_smul' c x := by ext i; fin_cases i <;> simp [OMA.S_mo_297180.zzbar, Complex.real_smul]

noncomputable def Lc : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) := LinearMap.toContinuousLinearMap Lz

lemma Lc_coe : (⇑Lc : ℂ → EuclideanSpace ℂ (Fin 2)) = OMA.S_mo_297180.zzbar := rfl

lemma zz_fderiv (z : ℂ) : fderiv ℝ OMA.S_mo_297180.zzbar z = Lc := by
  rw [← Lc_coe]; exact Lc.fderiv

end OMA.P_mo_297180

/-- Wirtinger via ‖φ_y ∓ Jφ_x‖² = 2(e ∓ ω); ∂̄φ of a harmonic map is antiholomorphic, so identity theorem (through dual functionals) gives (3); (4) by a continuous ±1 sign on a connected set; (5) direct computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ _ φ U hU hφ
    refine ⟨fun z hz => (hφ.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
    have hd : DifferentiableAt ℂ φ z := hφ.differentiableAt (hU.mem_nhds hz)
    have := OMA.P_mo_297180.conf_of_cr (fderiv ℝ φ z 1)
    show ‖fderiv ℝ φ z 1‖ = ‖fderiv ℝ φ z Complex.I‖ ∧
      OMA.S_mo_297180.metric (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I) = 0
    rw [OMA.P_mo_297180.cp_of_holo hd]
    exact this
  · intro E _ _ φ z
    exact OMA.P_mo_297180.part2 (OMA.S_mo_297180.dX φ z) (OMA.S_mo_297180.dY φ z)
  · intro E _ _ φ U hU hUc hφ
    have key : (∃ z₀ ∈ U, ∃ᶠ z in nhdsWithin z₀ {z₀}ᶜ, OMA.S_mo_297180.IsComplexPoint φ z) →
        DifferentiableOn ℂ φ U := by
      rintro ⟨z₀, hz₀, hfr⟩
      have hC2 : ∀ z ∈ U, ContDiffAt ℝ 2 φ z := by
        intro z hz
        obtain ⟨h1, _⟩ := hφ z hz
        exact h1
      have hdF : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z hz =>
        ((hC2 z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hsymm : ∀ z ∈ U, ∀ v w : ℂ,
          fderiv ℝ (fderiv ℝ φ) z v w = fderiv ℝ (fderiv ℝ φ) z w v := fun z hz =>
        (hC2 z hz).isSymmSndFDerivAt (by simp)
      have hlap : ∀ z ∈ U, fderiv ℝ (fderiv ℝ φ) z 1 1 +
          fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I = 0 := by
        intro z hz
        obtain ⟨_, h2⟩ := hφ z hz
        have h := h2.self_of_nhds
        rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h
        simpa [iteratedFDeriv_two_apply] using h
      let ψ : ℂ → E := fun z => fderiv ℝ φ z Complex.I - Complex.I • fderiv ℝ φ z 1
      let ψ' : ℂ → ℂ →L[ℝ] E := fun z =>
        (ContinuousLinearMap.apply ℝ E Complex.I).comp (fderiv ℝ (fderiv ℝ φ) z) -
          Complex.I • (ContinuousLinearMap.apply ℝ E (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ φ) z)
      have hψ : ∀ z ∈ U, HasFDerivAt ψ (ψ' z) z := fun z hz =>
        ((ContinuousLinearMap.apply ℝ E Complex.I).hasFDerivAt.comp z (hdF z hz).hasFDerivAt).sub
          (((ContinuousLinearMap.apply ℝ E (1 : ℂ)).hasFDerivAt.comp z
            (hdF z hz).hasFDerivAt).const_smul Complex.I)
      have hψI : ∀ z ∈ U, ψ' z Complex.I = -(Complex.I • ψ' z 1) := by
        intro z hz
        simp only [ψ', ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_smul',
          Pi.smul_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
          ContinuousLinearMap.apply_apply]
        rw [hsymm z hz Complex.I 1, eq_neg_of_add_eq_zero_right (hlap z hz)]
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
        abel
      have hg : ∀ ℓ : StrongDual ℂ E, DifferentiableOn ℂ (fun z => starRingEnd ℂ (ℓ (ψ z))) U := by
        intro ℓ z hz
        have h1 : HasFDerivAt (fun z => ℓ (ψ z)) ((ℓ.restrictScalars ℝ).comp (ψ' z)) z :=
          (ℓ.restrictScalars ℝ).hasFDerivAt.comp z (hψ z hz)
        have h2 := h1.star
        simp only [← starRingEnd_apply] at h2
        refine (OMA.P_mo_297180.cr h2 ?_).differentiableWithinAt
        simp [hψI z hz]
      have hzero : ∀ z ∈ U, ψ z = 0 := by
        intro z hz
        apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
        intro ℓ
        have hA := (hg ℓ).analyticOnNhd hU
        have hE := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀ (hfr.mono
          (fun w hw => by
            have : ψ w = 0 := sub_eq_zero.mpr hw
            simp [this]))
        have := hE hz
        simpa using this
      intro z hz
      have hdφ : DifferentiableAt ℝ φ z := (hC2 z hz).differentiableAt (by norm_num)
      exact (OMA.P_mo_297180.cr hdφ.hasFDerivAt (sub_eq_zero.mp (hzero z hz))).differentiableWithinAt
    refine ⟨key, ?_⟩
    rintro ⟨V, hVo, ⟨z₀, hz₀⟩, hVU, hVd⟩
    apply key
    refine ⟨z₀, hVU hz₀, ?_⟩
    have hev : ∀ᶠ z in nhds z₀, OMA.S_mo_297180.IsComplexPoint φ z :=
      Filter.eventually_of_mem (hVo.mem_nhds hz₀) fun z hz =>
        OMA.P_mo_297180.cp_of_holo (hVd.differentiableAt (hVo.mem_nhds hz))
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  · intro f0 U hU hUc hf hc
    have hdiff : ∀ z ∈ U, DifferentiableAt ℝ f0 z := fun z hz =>
      (hf.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
    have hcont : ContinuousOn (fun z => fderiv ℝ f0 z) U :=
      hf.continuousOn_fderiv_of_isOpen hU le_rfl
    have hX : ContinuousOn (fun z => fderiv ℝ f0 z 1) U := hcont.clm_apply continuousOn_const
    have hY : ContinuousOn (fun z => fderiv ℝ f0 z Complex.I) U :=
      hcont.clm_apply continuousOn_const
    have hpm : ∀ z ∈ U, fderiv ℝ f0 z Complex.I = Complex.I * fderiv ℝ f0 z 1 ∨
        fderiv ℝ f0 z Complex.I = -(Complex.I * fderiv ℝ f0 z 1) := fun z hz =>
      OMA.P_mo_297180.pm _ _ (hc z hz).1.1 (hc z hz).1.2
    rcases hUc.eq_or_eq_neg_of_sq_eq (f := fun z => fderiv ℝ f0 z Complex.I)
      (g := fun z => Complex.I * fderiv ℝ f0 z 1) hY (continuousOn_const.mul hX)
      (fun z hz => by
        simp only [Pi.pow_apply]
        rcases hpm z hz with h | h <;> rw [h]; ring)
      (fun hx => mul_ne_zero Complex.I_ne_zero (hc _ hx).2) with h | h
    · left
      intro z hz
      have hz' := h hz
      simp only at hz'
      exact (OMA.P_mo_297180.cr (hdiff z hz).hasFDerivAt (by rw [hz', smul_eq_mul])).differentiableWithinAt
    · right
      intro z hz
      have hz' := h hz
      simp only [Pi.neg_apply] at hz'
      have h2 := (hdiff z hz).hasFDerivAt.star
      simp only [← starRingEnd_apply] at h2
      refine (OMA.P_mo_297180.cr h2 ?_).differentiableWithinAt
      simp [hz']
  · refine ⟨fun z _ => ⟨?_, ?_⟩, fun z => ?_⟩
    · rw [← OMA.P_mo_297180.Lc_coe]; exact OMA.P_mo_297180.Lc.contDiff.contDiffAt
    · refine Filter.Eventually.of_forall (fun w => ?_)
      have : fderiv ℝ OMA.S_mo_297180.zzbar = fun _ => OMA.P_mo_297180.Lc := funext OMA.P_mo_297180.zz_fderiv
      simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
        iteratedFDeriv_two_apply, this]
    · have hX : OMA.S_mo_297180.dX OMA.S_mo_297180.zzbar z = OMA.S_mo_297180.zzbar 1 := by
        simp only [OMA.S_mo_297180.dX, OMA.P_mo_297180.zz_fderiv, OMA.P_mo_297180.Lc_coe]
      have hY : OMA.S_mo_297180.dY OMA.S_mo_297180.zzbar z =
          OMA.S_mo_297180.zzbar Complex.I := by
        simp only [OMA.S_mo_297180.dY, OMA.P_mo_297180.zz_fderiv, OMA.P_mo_297180.Lc_coe]
      simp only [OMA.S_mo_297180.IsConformalAt, OMA.S_mo_297180.IsComplexPoint,
        OMA.S_mo_297180.IsAntiComplexPoint, OMA.S_mo_297180.metric, hX, hY]
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, OMA.S_mo_297180.zzbar]
      · simp [PiLp.inner_apply, Fin.sum_univ_two, OMA.S_mo_297180.zzbar, RCLike.inner_apply']
      · intro h
        have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h
        simp [OMA.S_mo_297180.zzbar] at this
      · intro h
        have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 1) h
        simp [OMA.S_mo_297180.zzbar, Complex.ext_iff] at this <;> norm_num at this
      · intro h
        have := congrArg (fun x : EuclideanSpace ℂ (Fin 2) => x 0) h
        simp [OMA.S_mo_297180.zzbar, Complex.ext_iff] at this <;> norm_num at this
