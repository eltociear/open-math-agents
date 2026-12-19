import OMAStatements.S_mo_372161
namespace OMA.P_mo_372161
open OMA.S_mo_372161

def H (p : Entries) : ℂ := -p.1 ^ 2 - p.2.1 * p.2.2

lemma crit (L : Sections →ₗ[ℂ] Entries)
    (hL : (∀ u, (L u).2 = 0) ∨ ∃ v1 v2 v3 : Sections, L v1 = (0, 1, 0) ∧ L v2 = (0, 0, 1) ∧
      L v3 = (Complex.I, 1, 1)) (u : Sections) :
    u ∈ LinearMap.ker L ↔ ∀ v, H (L v) = 0 → H (L (u + v)) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hu v hv; rwa [map_add, hu, zero_add]
  · intro h
    have h0 := h 0 (by simp [H])
    rw [add_zero] at h0
    obtain ⟨w1, w2, w3, hw⟩ : ∃ a b c : ℂ, L u = (a, b, c) := ⟨_, _, _, rfl⟩
    rw [hw] at h0
    simp only [H] at h0
    rcases hL with hL | ⟨v1, v2, v3, h1, h2, h3⟩
    · have h2 := hL u
      rw [hw, Prod.mk_eq_zero] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have : w1 = 0 := by
        have : w1 ^ 2 = 0 := by linear_combination -h0
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      rw [hw, this]; rfl
    · have hA := h v1 (by rw [h1]; simp [H])
      have hB := h v2 (by rw [h2]; simp [H])
      have hC := h v3 (by rw [h3]; simp [H, Complex.I_sq])
      rw [map_add, hw, h1] at hA
      rw [map_add, hw, h2] at hB
      rw [map_add, hw, h3] at hC
      simp only [H, Prod.mk_add_mk] at hA hB hC
      have e3 : w3 = 0 := by linear_combination h0 - hA
      have e2 : w2 = 0 := by linear_combination h0 - hB
      subst e3 e2
      have e1 : 2 * Complex.I * w1 = 0 := by linear_combination -hC + h0 - Complex.I_sq
      have e1' : w1 = 0 := by
        rcases mul_eq_zero.mp e1 with h | h
        · exfalso; simp at h
        · exact h
      rw [hw, e1']; rfl

lemma evalPoly_single (n : ℕ) (x t : ℂ) : evalPoly (n + 1) x (Pi.single 0 t) = t := by
  simp [evalPoly, Pi.single_apply]

lemma evalPoly_zero (n : ℕ) (x : ℂ) : evalPoly n x 0 = 0 := map_zero _

lemma affineEval_apply (x : ℂ) (u : Sections) :
    affineEval x u = (evalPoly 4 x u.1, evalPoly 3 x u.2.1, x * evalPoly 3 x u.2.2) := rfl

lemma diagonal_snd (f : Sections →ₗ[ℂ] ℂ) (u : Sections) : (diagonal f u).2 = 0 := rfl

lemma cases (x : Point) : (∀ u, (evalFiber x u).2 = 0) ∨ ∃ v1 v2 v3 : Sections,
    evalFiber x v1 = (0, 1, 0) ∧ evalFiber x v2 = (0, 0, 1) ∧
      evalFiber x v3 = (Complex.I, 1, 1) := by
  rcases x with _ | uv
  · exact Or.inl (fun u => diagonal_snd _ u)
  · by_cases h : uv.1.1 = 0
    · left; intro u; simp only [evalFiber, if_pos h]; exact diagonal_snd _ u
    · right
      simp only [evalFiber, if_neg h, affineEval_apply]
      refine ⟨(0, Pi.single 0 1, 0), (0, 0, Pi.single 0 (uv.1.1)⁻¹),
        (Pi.single 0 Complex.I, Pi.single 0 1, Pi.single 0 (uv.1.1)⁻¹), ?_, ?_, ?_⟩ <;>
        simp only [evalPoly_single, evalPoly_zero, mul_zero, mul_inv_cancel₀ h]

lemma finrank_sections : Module.finrank ℂ Sections = 10 := by
  simp [Module.finrank_prod, Module.finrank_fin_fun]

end OMA.P_mo_372161

/-- The determinant is a nondegenerate quadratic form on the image of each fiber map, so the
null-cone condition forces vanishing; the fibers at q and s have rank 1 and 3 out of 10. -/
theorem OMA.solution : type_of% @OMA.S_mo_372161.main := by
  refine ⟨fun x u => OMA.P_mo_372161.crit _ (OMA.P_mo_372161.cases x) u, ?_, ?_⟩
  · have he : OMA.S_mo_372161.evalFiber OMA.S_mo_372161.q =
        OMA.S_mo_372161.diagonal (OMA.S_mo_372161.diagAt 0) := by
      simp [OMA.S_mo_372161.evalFiber, OMA.S_mo_372161.q]
    have hk : OMA.S_mo_372161.vanishing OMA.S_mo_372161.q =
        LinearMap.ker (OMA.S_mo_372161.diagAt 0) := by
      rw [OMA.S_mo_372161.vanishing, he, OMA.S_mo_372161.diagonal, LinearMap.ker_prod,
        LinearMap.ker_zero, inf_top_eq]
    have hs : LinearMap.range (OMA.S_mo_372161.diagAt 0) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro t
      exact ⟨(Pi.single 0 t, 0), OMA.P_mo_372161.evalPoly_single 3 0 t⟩
    have := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_372161.diagAt 0)
    rw [hs, finrank_top, Module.finrank_self, OMA.P_mo_372161.finrank_sections] at this
    rw [hk]; omega
  · have he : OMA.S_mo_372161.evalFiber OMA.S_mo_372161.s = OMA.S_mo_372161.affineEval 1 := by
      simp [OMA.S_mo_372161.evalFiber, OMA.S_mo_372161.s]
    have hs : LinearMap.range (OMA.S_mo_372161.affineEval 1) = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨a, b, c⟩
      refine ⟨(Pi.single 0 a, Pi.single 0 b, Pi.single 0 c), ?_⟩
      rw [OMA.P_mo_372161.affineEval_apply]
      simp only [OMA.P_mo_372161.evalPoly_single, one_mul]
    have := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_372161.affineEval 1)
    rw [hs, finrank_top, OMA.P_mo_372161.finrank_sections] at this
    have h3 : Module.finrank ℂ OMA.S_mo_372161.Entries = 3 := by
      simp [Module.finrank_prod]
    rw [h3] at this
    rw [OMA.S_mo_372161.vanishing, he]; omega
