import OMAStatements.S_mo_33670
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace OMA.P_mo_33670
open OMA.S_mo_33670

lemma sin_ne_zero_fun : Complex.sin ≠ 0 := by
  intro h
  have := congrFun h ((Real.pi / 2 : ℝ) : ℂ)
  rw [← Complex.ofReal_sin, Real.sin_pi_div_two] at this
  simp at this

lemma div_sin_neg (k : ℤ) :
    MeromorphicOn.divisor (Complex.sin)⁻¹ Set.univ ((k : ℂ) * Real.pi) < 0 := by
  rw [MeromorphicOn.divisor_inv]
  have hz : Complex.sin ((k : ℂ) * Real.pi) = 0 := Complex.sin_eq_zero_iff.mpr ⟨k, rfl⟩
  have h1 : analyticOrderAt Complex.sin ((k : ℂ) * Real.pi) ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ (fun _ => Complex.analyticAt_sin)]
    exact sin_ne_zero_fun
  have h0 : analyticOrderAt Complex.sin ((k : ℂ) * Real.pi) ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨Complex.analyticAt_sin, hz⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h1
  have hn0 : n ≠ 0 := by rintro rfl; exact h0 hn.symm
  have := MeromorphicOn.AnalyticOnNhd.divisor_apply (U := Set.univ) Complex.analyticOnNhd_sin
    (Set.mem_univ ((k : ℂ) * Real.pi))
  simp only [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, this, ← hn]
  have : ((n : ℕ∞).map (Nat.cast : ℕ → ℤ)) = ((n : ℤ) : WithTop ℤ) := rfl
  rw [this, WithTop.untop₀_coe]
  omega

end OMA.P_mo_33670

open OMA.S_mo_33670 OMA.P_mo_33670 in
/-- Compact sets meet a discrete divisor support finitely; 1/sin has poles at all kπ;
constants have zero divisor and the window of c is the non-open singleton {c}. -/
theorem OMA.solution : type_of% @OMA.S_mo_33670.main := by
  classical
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro f S hf K hK hKc
    refine ⟨hf.mono_set hK, ?_⟩
    refine ((MeromorphicOn.divisor f K).finiteSupport hKc).subset ?_
    intro z hz
    exact ne_of_lt hz
  · exact Complex.analyticOnNhd_sin.meromorphicOn.inv
  · rintro ⟨_, hfin⟩
    apply Set.infinite_of_injective_forall_mem (f := fun k : ℤ => (k : ℂ) * Real.pi) _
      (fun k => div_sin_neg k) hfin
    intro a b hab
    have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact_mod_cast mul_right_cancel₀ hpi hab
  · intro c
    have hW : Window c = {c} := by
      ext d
      simp only [Window, meromorphicOrderAt_const, sub_eq_zero, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      by_cases h : d = c
      · simp [h]
      · simp [h]
    refine ⟨⟨analyticOnNhd_const.meromorphicOn, ?_⟩, hW, ?_⟩
    · simp
    · rw [hW]; exact not_isOpen_singleton c
