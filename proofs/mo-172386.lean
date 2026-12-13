import OMAStatements.S_mo_172386
import Mathlib

open CategoryTheory Limits OMA.S_mo_172386 in
/-- The triangle commutes by projecting to both factors; the square is a pullback because a map to X ⨯ X whose two components agree after f is the same as a map to the fibre product; the last part composes the two stability properties. -/
theorem OMA.solution : type_of% @OMA.S_mo_172386.main := by
  intro C _ _ _ X Y f
  have h1 : relDiag f ≫ pbToProd f = absDiag X := by
    unfold relDiag pbToProd absDiag
    ext <;> simp [prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd]
  have w : pbToProd f ≫ prod.map f f = (pullback.fst f f ≫ f) ≫ absDiag Y := by
    unfold pbToProd absDiag
    ext <;> simp [pullback.condition, prod.lift_fst, prod.lift_snd]
  have hs : ∀ s : PullbackCone (prod.map f f) (absDiag Y),
      s.fst ≫ prod.fst ≫ f = s.snd ∧ s.fst ≫ prod.snd ≫ f = s.snd := by
    intro s
    have a := s.condition =≫ prod.fst
    have b := s.condition =≫ prod.snd
    simp [absDiag, prod.lift_fst, prod.lift_snd] at a b
    exact ⟨a, b⟩
  have h2 : IsPullback (pbToProd f) (pullback.fst f f ≫ f) (prod.map f f) (absDiag Y) := by
    refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
      (fun s => pullback.lift (s.fst ≫ prod.fst) (s.fst ≫ prod.snd)
        (by rw [Category.assoc, Category.assoc, (hs s).1, (hs s).2])) ?_ ?_ ?_⟩⟩
    · intro s
      unfold pbToProd
      ext <;> simp [prod.lift_fst, prod.lift_snd, pullback.lift_fst, pullback.lift_snd]
    · intro s
      simp [(hs s).1, pullback.lift_fst_assoc]
    · intro s m hm1 hm2
      have a := hm1 =≫ prod.fst
      have b := hm1 =≫ prod.snd
      simp [pbToProd, prod.lift_fst, prod.lift_snd] at a b
      apply pullback.hom_ext <;> simp [a, b, pullback.lift_fst, pullback.lift_snd]
  refine ⟨h1, h2, ?_⟩
  intro P hcomp hpb hY hrel
  rw [← h1]
  exact hcomp _ _ hrel (hpb h2 hY)
