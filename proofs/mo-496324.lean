import OMAStatements.S_mo_496324
/-- The projection and uniqueness axioms force q to intertwine H and G; then uniqueness of the small solution gives X.sol = p ∘ Y.sol, and injectivity of q transfers vanishing. -/
theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q hq hz hadd hsub hL hD hbr hpar hsmall
  have hH : ∀ w, X.H (q w) = q (Y.H w) := by
    intro w
    apply X.project
    · rw [← hL, Y.harm, hz]
    · exact ⟨q (Y.G w), by rw [← hL, Y.split, hsub]⟩
  have hG : ∀ w, q (Y.G w) = X.G (q w) := by
    intro w
    apply X.uniqueG
    · rw [← hL, Y.split, hsub, X.split, hH]
    · rw [hH, Y.normG, hz]
    · exact X.normG _
  have hsol : ∀ t, X.sol t = p (Y.sol t) := by
    intro t
    apply X.unique t _ (hsmall _ (Y.inBall t))
    have e := congrArg p (Y.fix t)
    rw [hadd, hpar, hD, hG, hbr] at e
    exact e
  have hquad : ∀ s t, OMA.S_mo_496324.quad X s t = q (OMA.S_mo_496324.quad Y s t) := by
    intro s t
    simp only [OMA.S_mo_496324.quad]
    rw [← hpar, ← hpar, ← hbr, hH]
  have hkur : ∀ t, OMA.S_mo_496324.kur X t = q (OMA.S_mo_496324.kur Y t) := by
    intro t
    simp only [OMA.S_mo_496324.kur]
    rw [hsol, ← hbr, hH]
  have hz' : ∀ w, q w = X.zero ↔ w = Y.zero := by
    intro w
    constructor
    · intro h; exact hq _ _ (h.trans hz.symm)
    · rintro rfl; exact hz
  refine ⟨hquad, hkur, fun t => ?_, fun t => ?_⟩
  · rw [hkur]; exact hz' _
  · rw [hquad]; exact hz' _
