import OMAStatements.S_mo_484263
import Mathlib

/-- The quotient by n-th powers has exponent dividing n, and the lift and map constructions of quotient groups give the universal property and functoriality. -/
theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  refine ⟨fun y => ?_, ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  · intro H _ φ hH
    have hle : (powMonoidHom n : G →* G).range ≤ φ.ker := by
      rintro _ ⟨g, rfl⟩
      rw [MonoidHom.mem_ker]
      show φ (g ^ n) = 1
      rw [map_pow]
      exact hH _
    refine ⟨QuotientGroup.lift _ φ hle, fun g => rfl, fun ψ hψ => ?_⟩
    refine MonoidHom.ext fun y => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hψ g]
    rfl
  · intro K _ N
    refine ⟨QuotientGroup.map _ _ N ?_, fun g => rfl⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨N g, (map_pow N g n).symm⟩
