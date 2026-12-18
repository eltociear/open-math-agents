import OMAStatements.S_mo_287850
open Filter Topology OnePoint

namespace OMA.P_mo_287850

theorem defect_apply {R : Type} [NormedCommRing R] (a : R) (v : ℕ → R) (i : ℕ) :
    OMA.S_mo_287850.defect a v i = if i = 0 then a * v 0 else v i := by
  by_cases h : i = 0
  · subst h
    simp [OMA.S_mo_287850.defect, OMA.S_mo_287850.rankOne]; ring
  · simp [OMA.S_mo_287850.defect, OMA.S_mo_287850.rankOne, h]

theorem defect_inj {R : Type} [NormedCommRing R] (a : R) (ha : ∀ x : R, a * x = 0 → x = 0) :
    Function.Injective (OMA.S_mo_287850.defect a) := by
  intro v w h
  have h0 := congrFun h 0
  rw [defect_apply, defect_apply, if_pos rfl, if_pos rfl] at h0
  have hv0 : v 0 = w 0 := by
    have := ha (v 0 - w 0) (by rw [mul_sub, h0, sub_self])
    exact sub_eq_zero.1 this
  funext i
  by_cases hi : i = 0
  · subst hi; exact hv0
  · have := congrFun h i
    rwa [defect_apply, defect_apply, if_neg hi, if_neg hi] at this

end OMA.P_mo_287850

/-- defect a multiplies coordinate 0 by a. Over ℤ_p take a = p (injective, 1 not hit). Over C(ℕ∪∞, ℚ_p) take a(n) = p^(2n), a(∞)=0: a non-zero-divisor, and a·c_m → b with b(n) = p^n, but b/a is unbounded, so the range is not closed. -/
theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p _
  have hpp : p.Prime := Fact.out
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hp2 : ‖(p : ℚ_[p])^2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (p:ℚ_[p])]
  constructor
  · let a : C(OnePoint ℕ, ℚ_[p]) := OnePoint.continuousMapMkNat (fun n => ((p:ℚ_[p])^2)^n) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp2)
    let b : C(OnePoint ℕ, ℚ_[p]) := OnePoint.continuousMapMkNat (fun n => (p:ℚ_[p])^n) 0
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1)
    let c : ℕ → C(OnePoint ℕ, ℚ_[p]) := fun m => OnePoint.continuousMapMkNat
      (fun n => if n ≤ m then ((p:ℚ_[p])^n)⁻¹ else 0) 0
      (tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop m] with n hn
        rw [if_neg (by omega)]))
    have hA : ∀ n : ℕ, a n = ((p:ℚ_[p])^2)^n := fun n => rfl
    have hAi : a ∞ = 0 := rfl
    have hB : ∀ n : ℕ, b n = (p:ℚ_[p])^n := fun n => rfl
    have hBi : b ∞ = 0 := rfl
    have hC : ∀ m n : ℕ, c m n = if n ≤ m then ((p:ℚ_[p])^n)⁻¹ else 0 := fun m n => rfl
    have hCi : ∀ m, c m ∞ = 0 := fun m => rfl
    have hsq : ∀ n : ℕ, ((p:ℚ_[p])^2)^n = (p:ℚ_[p])^n * (p:ℚ_[p])^n := fun n => by ring
    refine ⟨a, OMA.P_mo_287850.defect_inj a ?_, ?_⟩
    · intro x hx
      have h2 : ∀ n : ℕ, x n = 0 := by
        intro n
        have e := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f n) hx
        simp only [ContinuousMap.mul_apply, ContinuousMap.zero_apply, hA] at e
        exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (pow_ne_zero _ hp0))
      ext t
      refine OnePoint.rec ?_ ?_ t
      · have h1 : Tendsto (fun n : ℕ => x n) atTop (𝓝 (x ∞)) :=
          (OnePoint.continuous_iff_from_nat x).1 x.continuous
        have hf : (fun n : ℕ => x n) = fun _ => 0 := funext h2
        rw [hf] at h1
        rw [ContinuousMap.zero_apply]
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      · intro n; rw [ContinuousMap.zero_apply]; exact h2 n
    · intro hcl
      have hlim : Tendsto (fun m => OMA.S_mo_287850.defect a (Pi.single 0 (c m))) atTop
          (𝓝 (Pi.single 0 b)) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hi : i = 0
        · subst hi
          simp only [OMA.P_mo_287850.defect_apply, if_true, Pi.single_eq_same]
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp1).comp
              (tendsto_add_atTop_nat 1))
          rw [dist_eq_norm, Function.comp_apply]
          apply (ContinuousMap.norm_le _ (by positivity)).2
          intro t
          refine OnePoint.rec ?_ ?_ t
          · simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hAi, hBi, hCi,
              mul_zero, sub_zero, norm_zero]
            positivity
          · intro n
            simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, hA, hB, hC]
            split_ifs with hn
            · rw [hsq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), mul_one, sub_self,
                norm_zero]
              positivity
            · rw [mul_zero, zero_sub, norm_neg, norm_pow]
              exact pow_le_pow_of_le_one (norm_nonneg _) hp1.le (by omega)
        · simp [OMA.P_mo_287850.defect_apply, hi]
      obtain ⟨v, hv⟩ := hcl.mem_of_tendsto hlim (Eventually.of_forall fun m => ⟨_, rfl⟩)
      have h0 := congrFun hv 0
      rw [OMA.P_mo_287850.defect_apply, if_pos rfl, Pi.single_eq_same] at h0
      have hbd : ∀ n : ℕ, (p:ℝ)^n ≤ ‖v 0‖ := by
        intro n
        have e := congrArg (fun f : C(OnePoint ℕ, ℚ_[p]) => f n) h0
        simp only [ContinuousMap.mul_apply, hA, hB] at e
        have hq : (p:ℚ_[p])^n ≠ 0 := pow_ne_zero _ hp0
        have hvn : v 0 n = ((p:ℚ_[p])^n)⁻¹ := by
          apply mul_left_cancel₀ (pow_ne_zero n (pow_ne_zero 2 hp0))
          rw [e, hsq, mul_assoc, mul_inv_cancel₀ hq, mul_one]
        calc (p:ℝ)^n = ‖v 0 n‖ := by
              rw [hvn, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
          _ ≤ ‖v 0‖ := (v 0).norm_coe_le_norm _
      obtain ⟨n, hn⟩ := exists_nat_gt ‖v 0‖
      have h1 := hbd n
      have h2 : (n:ℝ) < (p:ℝ)^n := by exact_mod_cast Nat.lt_pow_self hpp.one_lt
      linarith
  · refine ⟨(p : ℤ_[p]), OMA.P_mo_287850.defect_inj _ ?_, ?_⟩
    · intro x hx
      exact (mul_eq_zero.1 hx).resolve_left (by exact_mod_cast hpp.ne_zero)
    · intro hs
      obtain ⟨v, hv⟩ := hs (Pi.single 0 1)
      have h0 := congrFun hv 0
      rw [OMA.P_mo_287850.defect_apply, if_pos rfl, Pi.single_eq_same] at h0
      have hu : IsUnit (p : ℤ_[p]) := IsUnit.of_mul_eq_one _ h0
      rw [PadicInt.isUnit_iff, PadicInt.norm_p] at hu
      have hp : (1:ℝ) < p := by exact_mod_cast hpp.one_lt
      have := inv_lt_one_of_one_lt₀ hp
      linarith
