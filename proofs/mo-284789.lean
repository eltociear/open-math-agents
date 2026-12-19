import OMAStatements.S_mo_284789
namespace OMA.P_mo_284789

/-- Scaling homeomorphism between two intervals `[0,a]` and `[0,b]`. -/
noncomputable def scale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Set.Icc (0 : ℝ) a ≃ₜ Set.Icc (0 : ℝ) b where
  toFun x := ⟨b / a * x, by
    obtain ⟨x, h0, h1⟩ := x
    refine ⟨by positivity, ?_⟩
    calc b / a * x ≤ b / a * a := by gcongr
      _ = b := by field_simp⟩
  invFun y := ⟨a / b * y, by
    obtain ⟨y, h0, h1⟩ := y
    refine ⟨by positivity, ?_⟩
    calc a / b * y ≤ a / b * b := by gcongr
      _ = a := by field_simp⟩
  left_inv x := by
    ext; simp only; field_simp
  right_inv y := by
    ext; simp only; field_simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end OMA.P_mo_284789

/-- The 2x2 and 2x4 boards are homeomorphic rectangles (scale one side) but have 2 and 5 domino tilings. -/
theorem OMA.solution : type_of% @OMA.S_mo_284789.main := by
  refine ⟨1, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨(Homeomorph.refl _).prodCongr
      (OMA.P_mo_284789.scale _ _ (by norm_num) (by norm_num))⟩
  · decide +kernel
