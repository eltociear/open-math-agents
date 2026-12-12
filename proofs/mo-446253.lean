import OMAStatements.S_mo_446253
import Mathlib

/-- affine isometric actions: evaluate at `v = 0` for the cocycle identity; fixed points are coboundaries -/
theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨fun g => Isometry.of_dist_eq fun v w => ?_, ?_, ?_⟩
  · rw [dist_add_right, LinearIsometryEquiv.dist_map]
  · constructor
    · rintro ⟨h1, -⟩ g h
      have h2 := h1 g h 0
      simp only [map_zero, zero_add] at h2
      rw [h2, add_comm]
    · intro hb
      have hb1 : b 1 = 0 := by
        have h2 := hb 1 1
        simpa using h2
      refine ⟨fun g h v => ?_, fun v => ?_⟩
      · rw [hb g h, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add]
        abel
      · rw [hb1, map_one, add_zero]
        rfl
  · constructor
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => eq_sub_iff_add_eq'.mpr (hv g)⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, fun g => eq_sub_iff_add_eq'.mp (hv g)⟩
