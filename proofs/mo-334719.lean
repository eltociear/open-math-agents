import OMAStatements.S_mo_334719
import Mathlib

namespace Pre0Mo334719
open OMA.S_mo_334719 Matrix

theorem castmul {n : ℕ} (U : Mat n ℤ) (z : Fin n → ℤ) :
    ((Int.castRingHom ℝ).mapMatrix U).mulVec (fun i => (z i : ℝ)) =
      fun i => ((U.mulVec z) i : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct]

theorem sub_of {n : ℕ} (A B : Mat n ℝ) (U : Mat n ℤ)
    (h : B = A * (Int.castRingHom ℝ).mapMatrix U) : lattice B ⊆ lattice A := by
  rintro _ ⟨z, rfl⟩
  refine ⟨U.mulVec z, ?_⟩
  show A.mulVec (fun i => ((U.mulVec z) i : ℝ)) = B.mulVec (fun i => (z i : ℝ))
  rw [h, ← castmul, Matrix.mulVec_mulVec]

theorem exists_of {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ U : Mat n ℤ, B = A * (Int.castRingHom ℝ).mapMatrix U := by
  have hcol : ∀ k : Fin n, ∃ z : Fin n → ℤ, A.mulVec (fun i => (z i : ℝ)) = fun i => B i k := by
    intro k
    have : (fun i => B i k) ∈ lattice A := by
      apply h
      refine ⟨Pi.single k 1, ?_⟩
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact this
  choose Z hZ using hcol
  refine ⟨Matrix.of (fun i k => Z k i), ?_⟩
  ext i k
  have := congrFun (hZ k) i
  rw [← this]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

end Pre0Mo334719

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  constructor
  · intro h
    obtain ⟨U, hU⟩ := Pre0Mo334719.exists_of A.val B.val h.ge
    obtain ⟨W, hW⟩ := Pre0Mo334719.exists_of B.val A.val h.le
    have hinj : Function.Injective ((Int.castRingHom ℝ).mapMatrix (m := Fin n)) := by
      intro X Y hXY
      ext i k
      have := congrFun (congrFun hXY i) k
      simpa using this
    have hUW : U * W = 1 := by
      apply hinj
      rw [map_mul, map_one]
      have : A.val * ((Int.castRingHom ℝ).mapMatrix U * (Int.castRingHom ℝ).mapMatrix W)
          = A.val * 1 := by
        rw [← mul_assoc, ← hU, ← hW, mul_one]
      -- cancel the unit B on the left
      have h2 := congrArg (fun M => A.inv * M) this
      simpa [← mul_assoc] using h2
    have hWU : W * U = 1 := by
      apply hinj
      rw [map_mul, map_one]
      have : B.val * ((Int.castRingHom ℝ).mapMatrix W * (Int.castRingHom ℝ).mapMatrix U)
          = B.val * 1 := by
        rw [← mul_assoc, ← hW, ← hU, mul_one]
      have h2 := congrArg (fun M => B.inv * M) this
      simpa [← mul_assoc] using h2
    exact ⟨⟨U, W, hUW, hWU⟩, hU⟩
  · rintro ⟨U, hU⟩
    apply Set.Subset.antisymm
    · have hA : A.val = B.val * (Int.castRingHom ℝ).mapMatrix U.inv := by
        rw [hU, mul_assoc, ← map_mul]
        have : U.val * U.inv = 1 := U.val_inv
        rw [this, map_one, mul_one]
      exact Pre0Mo334719.sub_of B.val A.val U.inv hA
    · exact Pre0Mo334719.sub_of A.val B.val U.val hU
