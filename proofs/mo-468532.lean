import OMAStatements.S_mo_468532
import Mathlib

namespace OMA.P_mo_468532

open Set Matrix ComplexConjugate OMA.S_mo_468532

theorem proj_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : V →L[ℂ] ℂ) (w v : V) : project q w v = v - ((q w)⁻¹ * q v) • w := by
  simp [project, ContinuousLinearMap.smulRight_apply, mul_comm]

theorem doubled_mul (a b : ℂ) : doubled (a * b) = doubled a * doubled b := by
  simp [doubled, map_mul, div_mul_div_comm]

theorem norm_doubled (d : ℂ) (h : d ≠ 0) : ‖doubled d‖ = 1 := by
  have : conj d ≠ 0 := by simpa using h
  simp [doubled, h]

end OMA.P_mo_468532

open Set Matrix ComplexConjugate OMA.S_mo_468532 OMA.P_mo_468532 in
/-- Chain rule plus uniqueness of derivatives; explicit projection formula; determinant algebra. -/
theorem OMA.solution : type_of% @OMA.S_mo_468532.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ _ π u s t x P U hx hU hmaps heq hu hπ
    have h1 : HasFDerivWithinAt (π ∘ u) (P.comp U) s x := hπ.comp x hu hmaps
    have h2 : HasFDerivWithinAt (π ∘ u) (ContinuousLinearMap.id ℝ ℂ) s x :=
      (hasFDerivWithinAt_id x s).congr (fun y hy => heq hy) (heq hx)
    have h3 := hU.eq h1 h2
    refine ⟨h3, fun z => ⟨U z, ?_⟩⟩
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L z) h3
    simpa using this
  · intro V _ _ X _ p a hp hsurj
    obtain ⟨w, hw⟩ := hsurj 1
    have hcw : Continuous fun x : X => p x w := hp.clm_apply continuous_const
    refine ⟨{x | p x w ≠ 0}, w, isOpen_ne_fun hcw continuous_const, by simp [hw], ?_, ?_, ?_⟩
    · simp only [proj_apply]
      have h1 : ContinuousOn (fun z : X × V => p z.1 w) ({x | p x w ≠ 0} ×ˢ univ) :=
        (hcw.comp continuous_fst).continuousOn
      have h2 : Continuous (fun z : X × V => p z.1 z.2) :=
        (hp.comp continuous_fst).clm_apply continuous_snd
      refine continuousOn_snd.sub ?_
      refine ContinuousOn.smul ?_ continuousOn_const
      refine ContinuousOn.mul ?_ h2.continuousOn
      refine h1.inv₀ ?_
      rintro z ⟨hz, -⟩
      exact hz
    · simp only [proj_apply]
      fun_prop
    · intro x hx
      have hx' : p x w ≠ 0 := hx
      refine ⟨fun c => ⟨(c / p x w) • w, ?_⟩, ?_, ?_⟩
      · simp [hx']
      · intro v hv
        simp only [proj_apply, map_sub, map_smul, smul_eq_mul, hv, hw]
        constructor
        · field_simp; ring
        · simp
      · intro v hv
        simp only [proj_apply, map_sub, map_smul, smul_eq_mul, hv, hw]
        constructor
        · simp
        · simp [hx']
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · intro X _ A b hA hb hdet hb0
      have hc : Continuous fun x => relative (A x) (b x) := by
        unfold relative
        exact ((continuous_id.matrix_det).comp hA).div hb hb0
      have hne : ∀ x, relative (A x) (b x) ≠ 0 := fun x => div_ne_zero (hdet x) (hb0 x)
      refine ⟨hc, ?_, fun x => ⟨hne x, norm_doubled _ (hne x)⟩⟩
      unfold doubled
      exact hc.div (Complex.continuous_conj.comp hc) (fun x => by simpa using hne x)
    · intro A B b c
      have : relative (A * B) (b * c) = relative A b * relative B c := by
        simp [relative, det_mul, div_mul_div_comm]
      exact ⟨this, by rw [this, doubled_mul]⟩
    · intro B C hB
      have key : ∀ D : Matrix (Fin n) (Fin n) ℂ, relative (fromBlocks B 0 C D) B.det = D.det := by
        intro D
        have hB' : B PUnit.unit PUnit.unit ≠ 0 := by simpa [det_unique] using hB
        simp only [relative, det_fromBlocks_zero₁₂]
        field_simp
      refine ⟨key, fun R hR => ?_⟩
      rw [key]
      have : (Complex.ofRealHom.mapMatrix R).det = ((R.det : ℝ) : ℂ) := by
        exact (RingHom.map_det Complex.ofRealHom R).symm
      rw [this]
      unfold doubled
      rw [Complex.conj_ofReal]
      exact div_self (by exact_mod_cast hR)
