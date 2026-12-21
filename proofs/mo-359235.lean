import OMAStatements.S_mo_359235
namespace OMA.P_mo_359235
open OMA.S_mo_359235

theorem expSymm (y : Set.Ioi (0 : ℝ)) : Real.expOrderIso.symm y = Real.log y := by
  rw [OrderIso.symm_apply_eq]
  ext
  simp [Real.exp_log y.2]

noncomputable def H : Punctured ≃ₜ Sphere3 × ℝ :=
  (homeomorphUnitSphereProd Plane).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) Real.expOrderIso.toHomeomorph.symm)

theorem H_fst (p : Punctured) : ((H p).1 : Plane) = ‖p.val‖⁻¹ • p.val := by
  simp [H]

theorem H_snd (p : Punctured) : (H p).2 = Real.log ‖p.val‖ := by
  change Real.expOrderIso.symm ((homeomorphUnitSphereProd Plane) p).2 = _
  rw [expSymm]
  simp

noncomputable def F : Punctured → Sphere3 × AddCircle (1 : ℝ) :=
  Prod.map id (fun t : ℝ => (t : AddCircle (1 : ℝ))) ∘ H

theorem normpos (p : Punctured) : 0 < ‖p.val‖ := by
  have := p.2
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at this
  exact norm_pos_iff.mpr this

theorem F_eq (p q : Punctured) : F p = F q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val := by
  have hp := normpos p
  have hq := normpos q
  simp only [F, Function.comp_apply]
  rw [Prod.ext_iff]
  simp only [Prod.map_fst, Prod.map_snd, id]
  rw [Subtype.ext_iff, H_fst, H_fst, H_snd, H_snd, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨h1, k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    have he : Real.exp ((-k : ℤ) : ℝ) = ‖p.val‖ / ‖q.val‖ := by
      rw [show ((-k : ℤ) : ℝ) = Real.log ‖p.val‖ - Real.log ‖q.val‖ by push_cast; linarith,
        Real.exp_sub, Real.exp_log hp, Real.exp_log hq]
    rw [he]
    calc p.val = ‖p.val‖ • (‖p.val‖⁻¹ • p.val) := by
          rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      _ = (‖p.val‖ / ‖q.val‖) • q.val := by
          rw [h1, smul_smul, div_eq_mul_inv]
  · rintro ⟨n, hn⟩
    have hnorm : ‖p.val‖ = Real.exp n * ‖q.val‖ := by
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine ⟨?_, -n, ?_⟩
    · rw [hnorm, hn, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne',
        mul_one]
    · rw [hnorm, Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp]
      simp

theorem F_open : IsOpenQuotientMap F :=
  (IsOpenQuotientMap.id.prodMap (QuotientAddGroup.isOpenQuotientMap_mk)).comp
    H.isOpenQuotientMap

noncomputable def ev : (ℤ →+ ℚ) ≃ₗ[ℚ] ℚ where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := zmultiplesHom ℚ r
  left_inv f := by ext; simp
  right_inv r := by simp

end OMA.P_mo_359235

/-- The charts are explicit rational maps checked by field algebra; F p = (p/‖p‖, log‖p‖ mod 1) is the polar-coordinate homeomorphism followed by id × (ℝ → ℝ/ℤ), an open quotient map; Hom(ℤ,ℚ) ≅ ℚ has odd dimension 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, ⟨OMA.P_mo_359235.F, OMA.P_mo_359235.F_open, OMA.P_mo_359235.F_eq⟩, ?_⟩
  · intro p
    by_contra h
    push Not at h
    apply p.2
    exact Prod.ext h.1 h.2
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_359235.chartX
      fun_prop (disch := exact hp)
    · simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.undoX, hp]
    · intro a ha
      simp only [OMA.S_mo_359235.chartX, Prod.smul_fst, Prod.smul_snd, Prod.mk.injEq, and_true]
      rw [Complex.real_smul, Complex.real_smul, mul_div_mul_left _ _ (by exact_mod_cast ha)]
    · intro hp2
      refine ⟨?_, ?_⟩
      · simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.switchChart, hp]
      · unfold OMA.S_mo_359235.switchChart
        have : (OMA.S_mo_359235.chartX p).1 ≠ 0 := by
          simp [OMA.S_mo_359235.chartX, hp, hp2]
        fun_prop (disch := exact this)
  · intro p hp
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_359235.undoX
      fun_prop
    · simp [OMA.S_mo_359235.chartX, OMA.S_mo_359235.undoX, hp]
  · rintro ⟨k, hk⟩
    rw [OMA.P_mo_359235.ev.finrank_eq, Module.finrank_self] at hk
    omega
