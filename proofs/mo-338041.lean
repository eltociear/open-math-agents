import OMAStatements.S_mo_338041

namespace OMA.P_mo_338041
open OMA.S_mo_338041 Filter Topology
open scoped RealInnerProductSpace

theorem second_le {φ : ℝ → ℝ} (hmax : IsLocalMax φ 0) (hc : ContinuousAt φ 0)
    (hd : deriv φ 0 = 0) : deriv (deriv φ) 0 ≤ 0 := by
  by_contra h
  rw [not_le] at h
  have hmin := isLocalMin_of_deriv_deriv_pos h hd hc
  have hconst : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have hd0 : deriv φ =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Filter.Eventually.eventually_nhds hconst] with t ht
    rw [(show φ =ᶠ[𝓝 t] fun _ => φ 0 from ht).deriv_eq]; simp
  rw [hd0.deriv_eq] at h
  simp at h

theorem curve (c : ℝ → Space) (S : Set ℝ) (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (hc : ContDiffOn ℝ 2 c S) (hmax : IsLocalMax (fun t => ‖c t‖ ^ 2) 0) :
    ⟪c 0, deriv c 0⟫ = 0 ∧ ⟪c 0, deriv (deriv c) 0⟫ + ‖deriv c 0‖ ^ 2 ≤ 0 := by
  have hd : ∀ t ∈ S, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc.differentiableOn (by norm_num) t ht).differentiableAt (hS.mem_nhds ht)).hasDerivAt
  have hc1 : ContDiffOn ℝ 1 (deriv c) S := hc.deriv_of_isOpen hS (by norm_num)
  have hdd : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 :=
    ((hc1.differentiableOn (by norm_num) 0 h0).differentiableAt (hS.mem_nhds h0)).hasDerivAt
  have hφ' : ∀ t ∈ S, HasDerivAt (fun t => ‖c t‖ ^ 2) (2 * ⟪c t, deriv c t⟫) t :=
    fun t ht => (hd t ht).norm_sq
  have heq : deriv (fun t => ‖c t‖ ^ 2) =ᶠ[𝓝 0] fun t => 2 * ⟪c t, deriv c t⟫ := by
    filter_upwards [hS.mem_nhds h0] with t ht
    exact (hφ' t ht).deriv
  have hψ : HasDerivAt (fun t => 2 * ⟪c t, deriv c t⟫)
      (2 * (⟪c 0, deriv (deriv c) 0⟫ + ⟪deriv c 0, deriv c 0⟫)) 0 :=
    ((hd 0 h0).inner ℝ hdd).const_mul 2
  have hfermat : deriv (fun t => ‖c t‖ ^ 2) 0 = 0 := hmax.deriv_eq_zero
  have hsec := second_le hmax (hφ' 0 h0).continuousAt hfermat
  rw [heq.deriv_eq, hψ.deriv, real_inner_self_eq_norm_sq] at hsec
  rw [(hφ' 0 h0).deriv] at hfermat
  constructor
  · linarith
  · linarith

end OMA.P_mo_338041

/-- At a point of the compact surface farthest from the origin, both coordinate curves have ‖X‖² locally maximal, so ⟪p,X_uu⟫,⟪p,X_vv⟫ ≤ -1 while ⟪p,u⟫=⟪p,v⟫=0, contradicting X_uu+X_vv ∈ span(u,v). -/
theorem OMA.solution : type_of% @OMA.S_mo_338041.main := by
  open OMA.S_mo_338041 Filter Topology in
  rintro ⟨s, hne, hcpt, hV⟩
  obtain ⟨p, hp, hmax⟩ := hcpt.exists_isMaxOn hne ((continuous_norm.pow 2).continuousOn)
  obtain ⟨U, V, X, hU, h0, hVo, hpV, hX0, hemb, himg, hXc, hinj, h⟩ := hV p hp
  dsimp only at h
  obtain ⟨hu, hv, huv, a, b, hab⟩ := h
  have hXs : ∀ z ∈ U, X z ∈ s := fun z hz => (himg ▸ Set.mem_image_of_mem X hz).1
  -- first curve
  have hS1 : IsOpen {t : ℝ | (t, (0:ℝ)) ∈ U} :=
    hU.preimage (continuous_id.prodMk continuous_const)
  have hS2 : IsOpen {t : ℝ | ((0:ℝ), t) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hc1 : ContDiffOn ℝ 2 (firstCurve X) {t : ℝ | (t, (0:ℝ)) ∈ U} :=
    hXc.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht => ht)
  have hc2 : ContDiffOn ℝ 2 (secondCurve X) {t : ℝ | ((0:ℝ), t) ∈ U} :=
    hXc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun t ht => ht)
  have hm1 : IsLocalMax (fun t => ‖firstCurve X t‖ ^ 2) 0 := by
    filter_upwards [hS1.mem_nhds (show (0:ℝ) ∈ {t : ℝ | (t, (0:ℝ)) ∈ U} from h0)] with t ht
    have := hmax (hXs _ ht)
    simp only [firstCurve, hX0]
    exact this
  have hm2 : IsLocalMax (fun t => ‖secondCurve X t‖ ^ 2) 0 := by
    filter_upwards [hS2.mem_nhds (show (0:ℝ) ∈ {t : ℝ | ((0:ℝ), t) ∈ U} from h0)] with t ht
    have := hmax (hXs _ ht)
    simp only [secondCurve, hX0]
    exact this
  obtain ⟨e1, f1⟩ := OMA.P_mo_338041.curve _ _ hS1 h0 hc1 hm1
  obtain ⟨e2, f2⟩ := OMA.P_mo_338041.curve _ _ hS2 h0 hc2 hm2
  have hp1 : firstCurve X 0 = p := hX0
  have hp2 : secondCurve X 0 = p := hX0
  rw [hp1] at e1 f1
  rw [hp2] at e2 f2
  rw [hu] at f1
  rw [hv] at f2
  have hsum := congrArg (fun w => inner ℝ p w) hab
  simp only [inner_add_right, real_inner_smul_right, e1, e2] at hsum
  linarith
