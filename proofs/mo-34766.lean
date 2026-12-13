import OMAStatements.S_mo_34766
import Mathlib

/-- A group is abelian iff multiplication (resp. inversion) is a homomorphism; both directions are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_34766.main := by
  intro G _
  refine ⟨⟨fun h => ⟨⟨⟨fun p => p.1 * p.2, by simp⟩, fun a b => ?_⟩, fun p => rfl⟩, ?_⟩,
    ⟨fun h => ⟨⟨⟨fun x => x⁻¹, by simp⟩, fun a b => ?_⟩, fun _ => rfl⟩, ?_⟩⟩
  · show (a.1 * b.1) * (a.2 * b.2) = a.1 * a.2 * (b.1 * b.2)
    rw [mul_assoc, mul_assoc, ← mul_assoc b.1, h b.1 a.2, mul_assoc]
  · rintro ⟨m, hm⟩ x y
    have h1 := m.map_mul (1, x) (y, 1)
    rw [hm, hm, hm] at h1
    simp at h1
    exact h1.symm
  · show (a * b)⁻¹ = a⁻¹ * b⁻¹
    rw [mul_inv_rev]
    exact h _ _
  · rintro ⟨i, hi⟩ x y
    have h1 := i.map_mul x⁻¹ y⁻¹
    rw [hi, hi, hi, mul_inv_rev, inv_inv, inv_inv] at h1
    exact h1.symm
