import OMAStatements.S_mo_511345

namespace OMA.P_mo_511345
open OMA.S_mo_511345 Filter Topology Set

lemma u_val (x : ℝ) : u.val x = expNegInvGlue x := rfl

lemma lin_mem (v : ℝ) (F : ℝ → ℝ) (hF : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (v * t) = 0) :
    v ∈ velocities F := by
  refine ⟨fun t => v * t, (contDiff_const.mul contDiff_id).contDiffAt, mul_zero v, ?_, hF⟩
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul v

lemma u_mem_pow (k : ℕ) : u ∈ m ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  let v : A := ⟨fun x => expNegInvGlue (k * x),
    expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)⟩
  have hv : v ∈ m := by
    show expNegInvGlue ((k : ℝ) * 0) = 0
    simp [expNegInvGlue.zero]
  have hvk : v ^ k = u := by
    apply Subtype.ext
    funext x
    rw [SubmonoidClass.coe_pow, Pi.pow_apply, u_val]
    show expNegInvGlue ((k : ℝ) * x) ^ k = expNegInvGlue x
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx, expNegInvGlue.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos hk'.le hx), zero_pow hk.ne']
    · have hkx : 0 < (k : ℝ) * x := mul_pos hk' hx
      simp only [expNegInvGlue, not_le.2 hx, not_le.2 hkx, if_false]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
  rw [← hvk]
  exact Ideal.pow_mem_pow hv k

end OMA.P_mo_511345

open OMA.S_mo_511345 OMA.P_mo_511345 Filter Topology Set in
/-- u is positive to the right of 0, and u = v^k with v(x) = expNegInvGlue(kx) ∈ m; velocities follow from the right derivative slope. -/
theorem OMA.solution : type_of% @OMA.S_mo_511345.main := by
  have h4 : velocities u.val = Iic 0 := by
    ext v
    constructor
    · rintro ⟨γ, -, h0, hd, hev⟩
      by_contra hv
      rw [mem_Iic, not_le] at hv
      have hs := hd.tendsto_slope_zero_right
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (γ (0 + t) - γ 0) :=
        hs.eventually (lt_mem_nhds hv)
      obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (hev.and self_mem_nhdsWithin)).exists
      rw [u_val, expNegInvGlue.zero_iff_nonpos] at ht2
      rw [zero_add, h0, sub_zero, smul_eq_mul] at ht1
      have ht : (0 : ℝ) < t := ht3
      have : 0 < γ t := by
        by_contra hc
        rw [not_lt] at hc
        have : t⁻¹ * γ t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) hc
        linarith
      linarith
    · intro hv
      apply lin_mem
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [u_val, expNegInvGlue.zero_iff_nonpos]
      have ht' : (0 : ℝ) < t := ht
      exact mul_nonpos_of_nonpos_of_nonneg hv ht'.le
  have h5 : velocities (fun _ => 0) = univ := by
    ext v
    simp only [mem_univ, iff_true]
    exact lin_mem v _ (Eventually.of_forall fun _ => rfl)
  refine ⟨?_, ?_, ?_, h4, h5, ?_⟩
  · intro h
    have h' : ∀ᶠ x in 𝓝[>] (0 : ℝ), u.val x = 0 := h.filter_mono nhdsWithin_le_nhds
    obtain ⟨x, hx1, hx2⟩ := (h'.and self_mem_nhdsWithin).exists
    rw [u_val] at hx1
    exact (expNegInvGlue.pos_of_pos hx2).ne' hx1
  · show expNegInvGlue 0 = 0
    exact expNegInvGlue.zero
  · intro k
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) le_sup_right
      rw [Ideal.span_le, singleton_subset_iff]
      exact le_sup_right (a := germZero) (u_mem_pow k)
    · exact sup_le_sup_right le_sup_left _
  · rw [h4, h5]
    intro h
    have : (1 : ℝ) ∈ Iic 0 := h ▸ mem_univ 1
    norm_num at this
