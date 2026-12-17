import OMAStatements.S_mo_406336

namespace OMA.P_mo_406336
open OMA.S_mo_406336

theorem app {R : Type} [CommRing R] (a b : List R) (T : R) :
    eulerPoly (a ++ b) T = eulerPoly a T * eulerPoly b T := by
  induction a with
  | nil => simp [eulerPoly]
  | cons x xs ih => simp only [List.cons_append, eulerPoly, ih]; ring

theorem one {R : Type} [CommRing R] (a : List R) (T : R) :
    eulerPoly (twistParams 1 a) T = eulerPoly a T := by
  simp [twistParams]

theorem sqE {R : Type} [CommRing R] (a : List R) (T : R) :
    eulerPoly (a.map (fun x => x * x)) (T * T) = eulerPoly a T * eulerPoly (twistParams (-1) a) T := by
  induction a with
  | nil => simp [eulerPoly, twistParams]
  | cons x xs ih =>
    simp only [List.map_cons, eulerPoly, twistParams] at ih ⊢
    rw [ih]; ring

theorem sqtw {R : Type} [CommRing R] (a : List R) :
    (twistParams (-1) a).map (fun x => x * x) = a.map (fun x => x * x) := by
  simp only [twistParams, List.map_map]
  congr 1; funext x; simp

end OMA.P_mo_406336

open OMA.S_mo_406336 OMA.P_mo_406336 in
/-- Induction on parameter lists: Euler polynomials multiply over append and 1-a²T² = (1-aT)(1+aT). -/
theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  have p1 : ∀ (R : Type) [CommRing R] (s : SplitType) (α : List R) (T : R),
      baseChangeEuler s α T = eulerPoly α T * eulerPoly (twistParams (quadSign s) α) T := by
    intro R _ s α T
    cases s
    · simp only [baseChangeEuler, quadSign, one]
    · simp only [baseChangeEuler, quadSign, sqE]
  refine ⟨p1, ?_, ?_, ?_, ?_⟩
  · intro R _ s α T
    cases s
    · simp only [baseChangeEuler, quadSign, one]
    · simp only [baseChangeEuler, quadSign, sqtw]
  · intro R _ β₁ β₂ T
    refine ⟨by simp only [automorphicIndEuler, app], ?_⟩
    simp only [automorphicIndEuler, app]; ring
  · intro R _ β₁ β₂ γ T
    refine ⟨by simp only [automorphicIndEuler, neg_mul_neg], ?_⟩
    rintro rfl
    simp only [automorphicIndEuler, sqE, app]
  · intro R _ s α T
    rw [p1, app]
