import OMAStatements.S_mo_270815

open Metric Set Topology

namespace OMA.P_mo_270815

open OMA.S_mo_270815

lemma mem_disk (a : Cylinder) : a.2.val • a.1.val ∈ closedBall (0 : ℂ) 1 := by
  have h1 : ‖a.1.val‖ = 1 := by simp
  have h2 := a.2.2
  rw [mem_closedBall_zero_iff, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg h2.1]
  exact h2.2

noncomputable def pmap (a : Cylinder) : ↥Disk := ⟨a.2.val • a.1.val, mem_disk a⟩

lemma pmap_cont : Continuous pmap := by
  unfold pmap
  fun_prop

lemma pmap_surj : Function.Surjective pmap := by
  rintro ⟨w, hw⟩
  rw [mem_closedBall_zero_iff] at hw
  by_cases h0 : w = 0
  · refine ⟨(⟨1, by simp⟩, ⟨0, by simp⟩), ?_⟩
    apply Subtype.ext
    simp [pmap, h0]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr h0
    refine ⟨(⟨(‖w‖⁻¹ : ℝ) • w, ?_⟩, ⟨‖w‖, norm_nonneg _, hw⟩), ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · apply Subtype.ext
      simp only [pmap, smul_smul]
      rw [mul_inv_cancel₀ hn.ne', one_smul]

lemma norm_sph (z : ↥Link) : ‖z.val‖ = 1 := by simp

lemma pmap_zero (a : Cylinder) : (pmap a).val = 0 ↔ a.2.val = 0 := by
  simp only [pmap, smul_eq_zero]
  have : a.1.val ≠ 0 := by
    intro h; have := norm_sph a.1; rw [h, norm_zero] at this; exact zero_ne_one this
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h this
  · intro h; exact Or.inl h

lemma pmap_eq (a b : Cylinder) : pmap a = pmap b ↔ a = b ∨ (a.2.val = 0 ∧ b.2.val = 0) := by
  constructor
  · intro h
    have hv : a.2.val • a.1.val = b.2.val • b.1.val := congrArg Subtype.val h
    have hn := congrArg norm hv
    rw [norm_smul, norm_smul, norm_sph, norm_sph, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg a.2.2.1, abs_of_nonneg b.2.2.1] at hn
    simp only [mul_one] at hn
    by_cases ht : a.2.val = 0
    · exact Or.inr ⟨ht, hn ▸ ht⟩
    · left
      rw [← hn] at hv
      have h1 : a.1.val = b.1.val := smul_right_injective ℂ ht hv
      exact Prod.ext (Subtype.ext h1) (Subtype.ext hn)
  · rintro (h | ⟨h1, h2⟩)
    · rw [h]
    · apply Subtype.ext
      simp [pmap, h1, h2]

end OMA.P_mo_270815

open OMA.P_mo_270815 in
/-- Polar coordinates: Mathlib's `homeomorphUnitSphereProd` for the punctured plane and the map
`(z, t) ↦ t • z` from the compact cylinder onto the Hausdorff disk as cone chart. -/
theorem OMA.solution : type_of% @OMA.S_mo_270815.main := by
  refine ⟨⟨inferInstance, inferInstance⟩, isOpen_compl_singleton, ?_, by simp, isCompact_sphere 0 1,
    closedBall_mem_nhds 0 one_pos, ⟨homeomorphUnitSphereProd ℂ⟩, pmap, ?_, fun a => rfl, pmap_zero,
    pmap_eq⟩
  · exact dense_compl_singleton 0
  · exact IsQuotientMap.of_surjective_continuous pmap_surj pmap_cont
