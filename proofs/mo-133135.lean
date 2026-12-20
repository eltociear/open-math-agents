import OMAStatements.S_mo_133135
import Mathlib
/-- If some A x ≠ 0 the bilinear equations kill B and C, contradicting surjectivity; then n·a = 1, t = 0 and a·d = ±1. -/
theorem OMA.solution : type_of% @OMA.S_mo_133135.main := by
  intro X A B C a b c d t hs hbil hat had
  have hA : ∀ x, A x = 0 := by
    intro x
    by_contra hx
    have hBx : B x = 0 := by
      have h := (hbil x x).1
      have : A x * B x = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hx
    have hCx : C x = 0 := by
      have h := (hbil x x).2
      have : A x * C x = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hx
    have hBy : ∀ y, B y = 0 := by
      intro y
      have h := (hbil x y).1
      rw [hBx, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hx
    have hCy : ∀ y, C y = 0 := by
      intro y
      have h := (hbil x y).2
      rw [hCx, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hx
    obtain ⟨n, y, -, h2, h3⟩ := hs 0 1 0
    obtain ⟨m, z, -, -, g3⟩ := hs 0 0 1
    rw [hBy, add_zero] at h2
    rw [hCy, add_zero] at h3 g3
    have hn : n ≠ 0 := by rintro rfl; simp at h2
    have hc : c = 0 := (mul_eq_zero.1 h3).resolve_left hn
    rw [hc, mul_zero] at g3
    exact absurd g3 (by norm_num)
  obtain ⟨n, y, h1, -, -⟩ := hs 1 0 0
  rw [hA, add_zero] at h1
  have ha : a = 1 ∨ a = -1 := Int.eq_one_or_neg_one_of_mul_eq_one' h1 |>.elim
    (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have ht : t = 0 := by
    rcases ha with rfl | rfl <;> linarith
  rw [ht, add_zero] at had
  refine ⟨hA, ha, ?_⟩
  rcases ha with rfl | rfl <;> rcases had with h | h <;> omega
