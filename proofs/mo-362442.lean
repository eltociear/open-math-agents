import OMAStatements.S_mo_362442
import Mathlib

/-- `ψ ∘ φ` is right `A`-linear and bijective, hence left multiplication by a unit `u`; then `f a = u⁻¹ g a u` -/
theorem OMA.solution : type_of% @OMA.S_mo_362442.main := by
  intro R A B _ _ _ _ _ _ _ g ψ hψl hψr φ
  have hφr : ∀ x c : A, φ (x * c) = MulOpposite.op c • φ x := by
    intro x c
    rw [← op_smul_eq_mul, map_smul]
  obtain ⟨u0, hu0⟩ : ∃ u0 : A, u0 = ψ (φ 1) := ⟨_, rfl⟩
  have hθ : ∀ x : A, ψ (φ x) = u0 * x := by
    intro x
    have h1 : φ x = MulOpposite.op x • φ 1 := by rw [← hφr, one_mul]
    rw [hu0, h1, hψr]
  obtain ⟨v, hv⟩ : ∃ v : A, u0 * v = 1 := by
    refine ⟨φ.symm (ψ.symm 1), ?_⟩
    rw [← hθ, LinearEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hinj : ∀ x y : A, u0 * x = u0 * y → x = y := by
    intro x y h
    rw [← hθ x, ← hθ y] at h
    exact φ.injective (ψ.injective h)
  have hvu : v * u0 = 1 := by
    apply hinj
    rw [← mul_assoc, hv, one_mul, mul_one]
  have hf : ∀ a : A, φ.symm (a • φ 1) = v * g a * u0 := by
    intro a
    apply hinj
    rw [← hθ, LinearEquiv.apply_symm_apply, hψl, ← hu0, ← mul_assoc, ← mul_assoc, hv, one_mul]
  have hgu : ∀ a b : A, v * g (a * b) * u0 = (v * g a * u0) * (v * g b * u0) := by
    intro a b
    rw [map_mul]
    calc v * (g a * g b) * u0 = v * g a * (u0 * v) * g b * u0 := by
          rw [hv, mul_one]; simp only [mul_assoc]
      _ = (v * g a * u0) * (v * g b * u0) := by simp only [mul_assoc]
  have hleft : ∀ a : A, g.symm (u0 * (v * g a * u0) * v) = a := by
    intro a
    have h1 : u0 * (v * g a * u0) * v = g a := by
      calc u0 * (v * g a * u0) * v = (u0 * v) * g a * (u0 * v) := by simp only [mul_assoc]
        _ = g a := by rw [hv, one_mul, mul_one]
    rw [h1, AlgEquiv.symm_apply_apply]
  have hright : ∀ b : A, v * g (g.symm (u0 * b * v)) * u0 = b := by
    intro b
    rw [AlgEquiv.apply_symm_apply]
    calc v * (u0 * b * v) * u0 = (v * u0) * b * (v * u0) := by simp only [mul_assoc]
      _ = b := by rw [hvu, one_mul, mul_one]
  have hadd : ∀ a b : A, v * g (a + b) * u0 = v * g a * u0 + v * g b * u0 := by
    intro a b
    rw [map_add, mul_add, add_mul]
  have hcomm : ∀ r : R, v * g (algebraMap R A r) * u0 = algebraMap R A r := by
    intro r
    rw [AlgEquiv.commutes, ← Algebra.commutes, mul_assoc, hvu, mul_one]
  refine ⟨{ toFun := fun a => v * g a * u0
            invFun := fun b => g.symm (u0 * b * v)
            left_inv := hleft
            right_inv := hright
            map_mul' := hgu
            map_add' := hadd
            commutes' := hcomm }, fun a => (hf a).symm, ⟨⟨u0, v, hv, hvu⟩, fun a => rfl⟩, ?_, ?_⟩
  · intro a x c
    apply ψ.injective
    show ψ (φ (v * g a * u0 * x * c)) = ψ (a • (MulOpposite.op c • φ x))
    rw [hθ, hψl, hψr, hθ]
    calc u0 * (v * g a * u0 * x * c) = (u0 * v) * g a * u0 * x * c := by simp only [mul_assoc]
      _ = g a * (u0 * x * c) := by rw [hv, one_mul]; simp only [mul_assoc]
  · intro y
    exact ⟨φ.symm y, by rw [← hφr, one_mul, LinearEquiv.apply_symm_apply]⟩
