import OMAStatements.S_mo_270403
open OMA.S_mo_270403

namespace OMA.P_mo_270403

def ext2 {X : Type} [Zero X] (v : Fin 2 → X) : Fin 3 → X :=
  fun i => if h : i.val < 2 then v ⟨i.val, h⟩ else 0

theorem ext2_inj {X : Type} [Zero X] : Function.Injective (ext2 (X := X)) := by
  intro a b h
  funext i
  have := congrFun h (Fin.castSucc i)
  simpa [ext2, i.isLt] using this

noncomputable def Ll : Coord 2 →ₗ[ℝ] Coord 3 where
  toFun := ext2
  map_add' a b := by
    funext i; by_cases h : i.val < 2 <;> simp [ext2, h]
  map_smul' c a := by
    funext i; by_cases h : i.val < 2 <;> simp [ext2, h]

noncomputable def Lmap : Coord 2 →L[ℝ] Coord 3 := LinearMap.toContinuousLinearMap Ll

theorem Lmap_apply (v : Coord 2) : Lmap v = ext2 v := rfl

theorem ext2_cont : Continuous (ext2 : Torus 2 → Torus 3) := by
  refine continuous_pi fun i => ?_
  by_cases h : i.val < 2
  · simp only [ext2, h, dif_pos]; exact continuous_apply _
  · simp only [ext2, h, dif_neg, not_false_eq_true]; exact continuous_const

end OMA.P_mo_270403

open OMA.P_mo_270403 in
/-- The coordinate inclusion of the flat complex 2-torus as the first two factors of the 3-torus is a complex (Kähler-calibrated) subtorus, and the holomorphic volume form restricts to zero, so the Cayley form equals the volume. -/
theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  refine ⟨ext2, Lmap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ext2_cont.isClosedEmbedding ext2_inj
  · refine (ext2_cont.prodMk continuous_const).isClosedEmbedding ?_
    intro a b h
    exact ext2_inj (congrArg Prod.fst h)
  · intro a b h
    exact ext2_inj h
  · intro x
    funext i
    by_cases h : i.val < 2 <;> simp [ext2, h, quotientPoint, Lmap_apply] <;> rfl
  · have hG : (fun j k : Fin 4 => metric (Lmap (positiveFrame j)) (Lmap (positiveFrame k))) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [metric, Lmap_apply, ext2, positiveFrame, Fin.sum_univ_three]
    simp only [volume, hG, Matrix.det_one, Real.sqrt_one]
    simp [wedgeHalfSquare, kahler, Lmap_apply, ext2, positiveFrame, Fin.sum_univ_three]
  · have hG : (fun j k : Fin 4 => metric (Lmap (positiveFrame j), (0 : Coord 1)).1
        (Lmap (positiveFrame k), (0 : Coord 1)).1 + metric (Lmap (positiveFrame j), (0 : Coord 1)).2
        (Lmap (positiveFrame k), (0 : Coord 1)).2) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
      ext j k
      fin_cases j <;> fin_cases k <;>
        simp [metric, Lmap_apply, ext2, positiveFrame, Fin.sum_univ_three]
    simp only [volume, hG, Matrix.det_one, Real.sqrt_one]
    unfold cayley
    have key : ∀ A : Fin 4 → Fin 4 → ℂ, (∀ j, A j 2 = 0) → Matrix.det A = 0 :=
      fun A h => Matrix.det_eq_zero_of_column_eq_zero (A := A) 2 h
    erw [key _ ?_]
    · simp [wedgeHalfSquare, kahler, Lmap_apply, ext2, positiveFrame, Fin.sum_univ_three]
    · intro j
      fin_cases j <;> simp [Lmap_apply, ext2, positiveFrame, Fin.append, Fin.addCases] <;> rfl
