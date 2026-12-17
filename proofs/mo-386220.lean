import OMAStatements.S_mo_386220
import Mathlib

open OMA.S_mo_386220 in
/-- All identities are ring/linear_combination computations; the divisibility characterizations follow by specializing the variables. -/
theorem OMA.solution : type_of% @OMA.S_mo_386220.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ τ h
    simp only [mat2Det, mat2Mul] at h ⊢
    constructor
    · ring
    · linear_combination c1 * h
  · rintro ⟨u1, r1, s1, t1⟩ ⟨u2, r2, s2, t2⟩ ⟨x, y⟩
    simp only [weierSubst, weierComp, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨u1, r1, s1, t1⟩ ⟨u2, r2, s2, t2⟩ ⟨u3, r3, s3, t3⟩
    simp only [weierComp, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro a₁ a₂ r s
    simp only [b2Inv, a1Trans, a2Trans]; ring
  · intro n
    constructor
    · rintro ⟨α, β, h⟩
      have h1 := h 0 0 1 0
      have h2 := h 1 0 0 1
      simp only [wt2Cobound, a1Trans, a2Trans] at h1 h2
      exact ⟨α, by linarith⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, 4 * k, fun a₁ a₂ r s => ?_⟩
      simp only [wt2Cobound, a1Trans, a2Trans]; ring
  · intro a₁ s; simp only [a1Trans]; ring
  · intro n
    constructor
    · rintro ⟨α, h⟩
      have h1 := h 0 1
      simp only [wt1Cobound, a1Trans] at h1
      exact ⟨α, by linarith⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k, fun a₁ s => ?_⟩
      simp only [wt1Cobound, a1Trans]; ring
