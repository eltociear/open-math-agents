import OMAStatements.S_mo_274979
import Mathlib

open OMA.S_mo_274979 in
/-- Sign reversal of the flip settles parts 1-3; the concrete model C1=(1,0), C1⁺=(-1,0),
C2=C2⁺=D1=(0,1) with semi-ample := nef on X⁺ realizes part 4. -/
theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    refine ⟨?_, le_of_lt F.D1_pos_C2plus⟩
    rw [F.flip_sign_reversal, F.D1_contracts_C1, mul_zero]
  · intro F D2 h1 h2
    refine ⟨F.ampleX_implies_baseLocusInR D2 ⟨h1, h2⟩, ?_⟩
    intro hs
    have := (F.semiAmplePlus_implies_nefPlus D2 hs).1
    rw [F.flip_sign_reversal] at this
    have hl := F.flipScale_pos
    nlinarith
  · intro F D2 h1 h2
    apply F.amplePlus_implies_semiAmplePlus
    refine ⟨?_, h2⟩
    rw [F.flip_sign_reversal]
    have hl := F.flipScale_pos
    nlinarith
  · let F : Rank2FlipData :=
      { D1 := (0, 1)
        C1 := (1, 0)
        C1plus := (-1, 0)
        C2 := (0, 1)
        C2plus := (0, 1)
        flipScale := 1
        flipScale_pos := by norm_num
        D1_contracts_C1 := by simp [pair]
        D1_pos_C2 := by simp [pair]
        D1_pos_C2plus := by simp [pair]
        flip_sign_reversal := by intro D; simp [pair]
        semiAmplePlus := fun D => 0 ≤ pair D (-1, 0) ∧ 0 ≤ pair D (0, 1)
        semiAmplePlus_implies_nefPlus := fun D h => h
        amplePlus_implies_semiAmplePlus := fun D h => ⟨le_of_lt h.1, le_of_lt h.2⟩
        baseLocusInR := fun _ => True
        ampleX_implies_baseLocusInR := fun _ _ => trivial }
    refine ⟨F, (1, 1), (-1, -1), (-1, 1), ?_⟩
    simp [F, pair]
