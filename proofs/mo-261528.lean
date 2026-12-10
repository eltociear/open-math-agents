import OMAStatements.S_mo_261528
import Mathlib.Tactic

open OMA.S_mo_261528 in
/-- Every clause is an elementary polynomial identity over ℤ; orbit separation uses
(p12 - q12) * (p12 + q34) = 0 derived from the Klein quadric. -/
theorem OMA.solution : type_of% @OMA.S_mo_261528.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W omega V hanti
    refine ⟨?_, ?_⟩
    · intro v hv w hw
      have := hw v hv
      rw [hanti, this, neg_zero]
    · constructor
      · intro h
        refine ⟨fun u v hu hv => (h v).2 hv u hu, fun w hw => (h w).1 hw⟩
      · rintro ⟨hiso, hsub⟩ w
        exact ⟨hsub w, fun hw v hv => hiso v w hv hw⟩
  · refine ⟨fun v => by simp [omega2]; try ring, fun v w => by simp [omega2, sub_eq_zero]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [OnKleinQuadric, pluckerOf]; ring
    · rintro ⟨a, b, c, d, e, f⟩; simp [sympSigma]
    · rintro ⟨a, b, c, d, e, f⟩ h
      simp only [OnKleinQuadric, sympSigma] at h ⊢; linarith
    · rintro ⟨a, b, c, d, e, f⟩
      simp only [sympSigma, antiInv, Plucker4.mk.injEq]
      constructor
      · rintro ⟨h1, -, -, -, -, -⟩; linarith
      · intro h; exact ⟨by linarith, trivial, trivial, trivial, trivial, by linarith⟩
    · intro u v; simp [antiInv, pluckerOf, omega4]; try ring
    · rintro ⟨a, b, c, d, e, f⟩ h
      simp only [OnKleinQuadric, antiInv, branchQuad, quotMap] at h ⊢
      linear_combination 4 * h
    · rintro ⟨a, b, c, d, e, f⟩ h
      have hh : (a + f) * (a + f) = (a - f) * (a - f) + 4 * (b * e - c * d) := by
        simp only [OnKleinQuadric] at h; linear_combination 4 * h
      simp only [antiInv, branchQuad, quotMap]
      rw [← hh]
      constructor
      · intro h0; rw [h0]; ring
      · intro h0; exact mul_self_eq_zero.mp h0
    · rintro ⟨a, b, c, d, e, f⟩; simp [quotMap, sympSigma]; try ring
    · rintro ⟨a, b, c, d, e, f⟩; simp [antiInv, sympSigma]; try ring
    · rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ hp hq
      simp only [OnKleinQuadric] at hp hq
      simp only [quotMap, sympSigma, Prod.mk.injEq, Plucker4.mk.injEq]
      constructor
      · rintro ⟨h0, rfl, rfl, rfl, rfl⟩
        have key : (a - a') * (a + f') = 0 := by
          have hf : f = a - a' + f' := by linarith
          subst hf
          linear_combination hp - hq
        rcases mul_eq_zero.mp key with h | h
        · left; refine ⟨by linarith, rfl, rfl, rfl, rfl, by linarith⟩
        · right; refine ⟨by linarith, rfl, rfl, rfl, rfl, by linarith⟩
      · rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · refine ⟨by ring, rfl, rfl, rfl, rfl⟩
    · simp only [omega4, pluckerOf, sympSigma]
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
      simp
