import OMAStatements.S_mo_298846
import Mathlib

open OMA.S_mo_298846 in
/-- Diagram chase using the inverse of pCover; for part 4 the off-diagonal pair (0,1). -/
theorem OMA.solution : type_of% @OMA.S_mo_298846.main := by
  have part2 : ∀ (D : IsogenyCompletionDiagram) (z : D.barCover.Carrier),
      snakeMap D z = D.hatQuot.one ↔
      ∃ x : D.hatCover.Carrier, D.piHat.toFun x = D.hatQuot.one ∧ D.pCover.toFun x = z := by
    intro D z
    constructor
    · intro h
      exact ⟨D.pCoverInv.toFun z, h, D.pCover_right_inv z⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [snakeMap, D.pCover_left_inv, hx]
  refine ⟨?_, part2, ?_, ?_⟩
  · intro D z w hz
    refine ⟨?_, ?_⟩
    · simp only [inCongruenceKernel, snakeMap, D.comm, D.pCover_right_inv, hz]
    · simp only [snakeMap, D.pCoverInv.map_mul, D.piHat.map_mul]
  · intro D hsurj
    constructor
    · intro hcsp z hz
      apply (part2 D z).1
      apply hcsp
      simp only [inCongruenceKernel, snakeMap, D.comm, D.pCover_right_inv, hz]
    · intro hker g hg
      obtain ⟨x, rfl⟩ := hsurj g
      have h1 : D.piBar.toFun (D.pCover.toFun x) = D.barQuot.one := by
        rw [← D.comm]; exact hg
      obtain ⟨x', hx', hxx⟩ := hker _ h1
      have : x' = x := by
        have := congrArg D.pCoverInv.toFun hxx
        simpa [D.pCover_left_inv] using this
      rw [← this]; exact hx'
  · intro n hn
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    intro x h
    simp only [diagRoots, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    simp [Fin.ext_iff] at h2
