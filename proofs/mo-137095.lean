import OMAStatements.S_mo_137095
import Mathlib

namespace Pre0Mo137095
open OMA.S_mo_137095

theorem coord_zero {N : ℕ} (w : Point N → ℝ) (hmax : ∀ x, w x ≤ w 0) (i : Fin N) :
    coordinateDeriv i w 0 = 0 := by
  unfold coordinateDeriv
  apply IsLocalMax.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro t
  simpa using hmax _

theorem dil_zero {N : ℕ} (w : Point N → ℝ) (h0 : w 0 = 1) :
    dilationMode w 0 = ((N : ℝ) - 2) / 2 := by
  unfold dilationMode
  have e : (fun scale : ℝ => dilated w scale (0 : Point N)) =
      fun s : ℝ => s ^ (((N : ℝ) - 2) / 2) := by
    funext s
    simp only [dilated, smul_zero, h0, mul_one]
    rfl
  rw [e]
  have := Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := ((N : ℝ) - 2) / 2)
    (Or.inl one_ne_zero)
  rw [this.deriv]
  simp

end Pre0Mo137095

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN _ _ _ hmax h0 _ hmem
  have hle : Submodule.span ℝ (Set.range (fun i : Fin N => OMA.S_mo_137095.coordinateDeriv i w))
      ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : OMA.S_mo_137095.Point N => ℝ) 0) := by
    rw [Submodule.span_le]
    rintro f ⟨i, rfl⟩
    exact Pre0Mo137095.coord_zero w hmax i
  have h := hle hmem
  have h2 : OMA.S_mo_137095.dilationMode w 0 = 0 := h
  rw [Pre0Mo137095.dil_zero w h0] at h2
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith
