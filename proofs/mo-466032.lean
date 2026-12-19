import OMAStatements.S_mo_466032
namespace OMA.P_mo_466032
open OMA.S_mo_466032

lemma two_cases (a : G) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma h11 : (1 : G) + 1 = 0 := by decide

lemma hh : halfPeriod + halfPeriod = 0 := by
  unfold halfPeriod
  rw [← AddCircle.coe_add]
  norm_num

lemma hne : halfPeriod ≠ 0 := by
  unfold halfPeriod
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

end OMA.P_mo_466032

/-- Coboundaries on ℤ/2 depend only on f(0,1)-f(0,0) and f(1,0)-f(0,0); the cocycle equations
reduce every cocycle to these plus a 2-torsion value at (1,1,1), and gen is not a coboundary
since δf(1,1,1) = -δf(1,0,1). -/
theorem OMA.solution : type_of% @OMA.S_mo_466032.main := by
  refine ⟨measurable_of_finite _, ?_, ?_, ?_⟩
  · intro a b c d
    rcases OMA.P_mo_466032.two_cases a with rfl | rfl <;>
    rcases OMA.P_mo_466032.two_cases b with rfl | rfl <;>
    rcases OMA.P_mo_466032.two_cases c with rfl | rfl <;>
    rcases OMA.P_mo_466032.two_cases d with rfl | rfl <;>
    simp [OMA.S_mo_466032.generator, OMA.P_mo_466032.h11, OMA.P_mo_466032.hh]
  · rintro ⟨f, -, hf⟩
    have e1 := hf 1 1 1
    have e2 := hf 1 0 1
    simp only [OMA.S_mo_466032.generator, OMA.S_mo_466032.deltaTwo, OMA.P_mo_466032.h11,
      add_zero, zero_add] at e1 e2
    simp at e1 e2
    apply OMA.P_mo_466032.hne
    rw [e1, (sub_eq_zero.mp e2.symm)]
    abel
  · intro w _ hw
    have e0 := hw 0 0 0 0
    have e1 := hw 0 0 1 0
    have e2 := hw 1 1 0 0
    have e3 := hw 1 0 0 1
    have e4 := hw 1 1 1 1
    have e5 := hw 0 0 1 1
    simp only [OMA.P_mo_466032.h11, add_zero, zero_add] at e0 e1 e2 e3 e4 e5
    have W000 : w 0 0 0 = 0 := by linear_combination (norm := module) e0
    have W010 : w 0 1 0 = 0 := by linear_combination (norm := module) e1
    have W110 : w 1 1 0 = -w 1 0 0 := by linear_combination (norm := module) e2 + W000
    have W101 : w 1 0 1 = w 0 0 1 + w 1 0 0 := by
      linear_combination (norm := module) (-1 : ℤ) • e3
    have W011 : w 0 1 1 = -w 0 0 1 := by linear_combination (norm := module) e5 + W000
    have T2 : (2 : ℤ) • (w 1 1 1 + w 0 0 1 + w 1 0 0) = 0 := by
      linear_combination (norm := module) e4 + W011 - W101 + W110
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (w 1 1 1 + w 0 0 1 + w 1 0 0)
    have h2t : ((((2 : ℤ) • t : ℝ)) : OMA.S_mo_466032.Coeff) = 0 := by
      rw [AddCircle.coe_zsmul]
      rw [show ((t : ℝ) : OMA.S_mo_466032.Coeff) = _ from ht]
      exact T2
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp h2t
    have Hn : k • OMA.S_mo_466032.halfPeriod = w 1 1 1 + w 0 0 1 + w 1 0 0 := by
      unfold OMA.S_mo_466032.halfPeriod
      rw [← AddCircle.coe_zsmul, ← ht]
      congr 1
      simp only [zsmul_eq_mul, mul_one] at hk ⊢
      push_cast at hk
      linarith
    have W111 : w 1 1 1 = k • OMA.S_mo_466032.halfPeriod - w 0 0 1 - w 1 0 0 := by
      rw [Hn]; abel
    refine ⟨k, fun a b => if a = 0 ∧ b = 1 then w 0 0 1 else if a = 1 ∧ b = 0 then -w 1 0 0 else 0,
      measurable_of_finite _, ?_⟩
    intro a b c
    rcases OMA.P_mo_466032.two_cases a with rfl | rfl <;>
    rcases OMA.P_mo_466032.two_cases b with rfl | rfl <;>
    rcases OMA.P_mo_466032.two_cases c with rfl | rfl <;>
    simp [OMA.S_mo_466032.generator, OMA.S_mo_466032.deltaTwo, OMA.P_mo_466032.h11,
      W000, W010, W011, W101, W110, W111] <;> abel
