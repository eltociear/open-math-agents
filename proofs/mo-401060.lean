import OMAStatements.S_mo_401060

namespace OMA.P_mo_401060
open OMA.S_mo_401060

lemma includeFinite_apply (y : FiniteParticles) (m : ℕ) : (includeFinite y) m = y m := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a c =>
    simp only [includeFinite, Finsupp.linearCombination_single, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : a = m
    · subst h; simp
    · simp [h, Ne.symm h]

lemma geom_mem : Memℓp (fun n : ℕ => ((1 / 2 : ℂ)) ^ n) 2 := by
  apply memℓp_gen
  have : (fun n : ℕ => ‖((1 / 2 : ℂ)) ^ n‖ ^ (2 : ENNReal).toReal) = fun n => ((1 / 4 : ℝ)) ^ n := by
    funext n
    rw [norm_pow]
    simp only [ENNReal.toReal_ofNat]
    rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [this]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

end OMA.P_mo_401060

open OMA.S_mo_401060 OMA.P_mo_401060 in
/-- A rank-one operator sending the vacuum to an infinitely supported vector is not realized by a finite-particle operator; and at energy π/2, time 1 the one-particle evolution phase is -i but the Heisenberg creation gives i. -/
theorem OMA.solution : type_of% @OMA.S_mo_401060.main := by
  refine ⟨?_, ?_⟩
  · intro H
    let v : Fock := ⟨fun n : ℕ => ((1 / 2 : ℂ)) ^ n, geom_mem⟩
    let e0 : Fock := lp.single 2 0 1
    obtain ⟨P, -, hP⟩ := H ((innerSL ℂ e0).smulRight v)
    have h0 := hP (Finsupp.single 0 1)
    have hi : includeFinite (Finsupp.single 0 1) = e0 := by
      simp [includeFinite, e0]
    rw [hi] at h0
    have he : (inner ℂ e0 e0 : ℂ) = 1 := by
      simp [e0]
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, he, one_smul] at h0
    set y := P (Finsupp.single 0 1)
    obtain ⟨m, hm⟩ := y.support.exists_nat_subset_range
    have hy : y m = 0 := by
      by_contra hne
      have := hm (Finsupp.mem_support_iff.mpr hne)
      simp at this
    have := congrArg (fun w : Fock => w m) h0
    simp only at this
    rw [includeFinite_apply, hy] at this
    have hv : v m = ((1 / 2 : ℂ)) ^ m := rfl
    rw [hv] at this
    exact pow_ne_zero m (by norm_num) this
  · intro H
    have h := H (Real.pi / 2) 1 [1]
    have h1 := congrArg (fun w : FiniteParticles => w 1) h
    simp [evolve, heisenbergCreate, create, Finsupp.linearCombination_single] at h1
    rw [← Finsupp.single_mul, mul_one, Finsupp.linearCombination_single, Complex.exp_neg,
      show (↑Real.pi / 2 * Complex.I) = (↑Real.pi / 2 * Complex.I : ℂ) from rfl,
      Complex.exp_pi_div_two_mul_I] at h1
    simp at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    simp at h2 h3
    norm_num at h3
