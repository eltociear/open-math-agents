import OMAStatements.S_mo_456726
import Mathlib
/-- Transcendence-degree count: with y ≠ y' (resp. a common jet) every form loses two degrees, so 4N ≤ r + t ≤ 7 + (4N − 8), a contradiction; then cancellation gives x = x'. -/
theorem OMA.solution : type_of% @OMA.S_mo_456726.main := by
  intro A X add van jet N r t u hcan hr0 hr5 hr1 hadd h4 ht hvan hjet Y
  refine ⟨fun x x' y y' hx hx' hy hy' he => ?_, fun x y hx hy hj => ?_⟩
  · have hyy : y = y' := by
      by_contra hne
      have hb : ∀ i, u [y', y, x, x'] i + 2 ≤ N := fun i =>
        hvan _ i y y' (by simp) (by simp) hne (hy i) (hy' i)
      have e1 := hadd x x' y y' he
      have e2 := hr5 y [x, x']
      have e3 := hr1 x [x'] hx
      have e4 := hr1 x' [] hx'
      have e5 := h4 [y', y, x, x']
      have e6 := ht [y', y, x, x']
      have b0 := hb 0
      have b1 := hb 1
      have b2 := hb 2
      have b3 := hb 3
      have e0 := hr0
      omega
    subst hyy
    exact ⟨hcan x x' y he, rfl⟩
  · have hb : ∀ i, u [x, y] i + 2 ≤ N := fun i =>
      hjet _ i x y (by simp) (by simp) hx (hy i) (hj i)
    have e1 := hr1 x [y] hx
    have e2 := hr5 y []
    have e5 := h4 [x, y]
    have e6 := ht [x, y]
    have b0 := hb 0
    have b1 := hb 1
    have b2 := hb 2
    have b3 := hb 3
    have e0 := hr0
    omega
