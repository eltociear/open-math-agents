import OMAStatements.S_mo_42284
import Mathlib
/-- Take u = x - σ x for x not fixed by σ, so σ u = -u and r u = 0; witnesses p=(1,0), q=(1,u), a=(1,0), b=(0,1). -/
theorem OMA.solution : type_of% @OMA.S_mo_42284.main := by
  intro R k _ _ _ _ _ r σ hσ hr ⟨x, hx⟩
  have hsu : σ (x - σ x) = -(x - σ x) := by rw [map_sub, hσ]; ring
  have hu : x - σ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  refine ⟨x - σ x, hu, by rw [map_sub, hr, sub_self], ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hu)
  · intro p
    simp only [OMA.S_mo_42284.F, map_add, map_mul, hsu, hσ]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · intro p
    simp only [OMA.S_mo_42284.F, OMA.S_mo_42284.T, map_add, map_mul, hsu, hσ, map_ofNat]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring
  · refine ⟨(1, 0), (1, x - σ x), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red, hr]
    · simp [OMA.S_mo_42284.F, hu]
    · simp [OMA.S_mo_42284.F, hsu, hu, sub_eq_zero, hx]
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.F]
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.F, hσ]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.red]
    · simp [OMA.S_mo_42284.proportional, OMA.S_mo_42284.red]
