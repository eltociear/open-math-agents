import OMAStatements.S_mo_289524
import Mathlib

namespace OMA.P_mo_289524
open OMA.S_mo_289524

theorem cancel {R : Type} [CommRing R] (lam lamInv : R) (hl : lam * lamInv = 1) (n : ℕ) (a : R)
    (h : lam ^ n * a = 0) : a = 0 := by
  have hp : lam ^ n * lamInv ^ n = 1 := by rw [← mul_pow, hl, one_pow]
  calc a = lamInv ^ n * (lam ^ n * a) := by linear_combination (-a) * hp
    _ = 0 := by rw [h, mul_zero]

theorem part1 {R : Type} [CommRing R] (h2 : ∀ a b : R, (2 : R) * a = (2 : R) * b → a = b)
    (h3 : ∀ a b : R, (3 : R) * a = (3 : R) * b → a = b)
    (lam lamInv r s t g2 g3 g2' g3' : R) (hl : lam * lamInv = 1)
    (hT : IsWeierstrassTransform lam r s t g2 g3 g2' g3') :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ g2' = lam ^ 4 * g2 ∧ g3' = lam ^ 6 * g3 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := hT
  have hs : s = 0 := by
    have h := cancel lam lamInv hl 3 (2 * s) (by linear_combination e1)
    exact h2 s 0 (by rw [h, mul_zero])
  have ht : t = 0 := by
    have h := cancel lam lamInv hl 3 (2 * t) (by linear_combination e2)
    exact h2 t 0 (by rw [h, mul_zero])
  subst hs
  subst ht
  have hr : r = 0 := by
    have h := cancel lam lamInv hl 4 (3 * r) (by linear_combination (-1 : R) * e3)
    exact h3 r 0 (by rw [h, mul_zero])
  subst hr
  have hg2 : g2' = lam ^ 4 * g2 := by
    have h := cancel lam lamInv hl 2 (g2' - lam ^ 4 * g2) (by linear_combination e4)
    exact sub_eq_zero.mp h
  exact ⟨rfl, rfl, rfl, hg2, by linear_combination e5⟩

end OMA.P_mo_289524

open OMA.S_mo_289524 OMA.P_mo_289524

/-- Cancelling the unit `lam` and the non-zero-divisors 2, 3 forces `r = s = t = 0` and the weights 4, 6;
everything else is a commutative-ring identity closed by `linear_combination`. -/
theorem OMA.solution : type_of% @OMA.S_mo_289524.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ h2 h3 lam lamInv r s t g2 g3 g2' g3' hl hT
    obtain ⟨hr, hs, ht, hg2, hg3⟩ := part1 h2 h3 lam lamInv r s t g2 g3 g2' g3' hl hT
    subst hr hs ht hg2 hg3
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [weierstrassPoly]
      ring
    · simp only [weierstrassDisc]
      ring
    · linear_combination (lamInv * (lam * lamInv + 1)) * hl
    · intro f f'
      constructor
      · intro h
        linear_combination lam * h - f' * hl
      · intro h
        linear_combination lamInv * h + f * hl
  · intro R _ I u uInv hc
    obtain ⟨c1, c2, c3⟩ := hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        simp only [cocyclePow]
        rw [← mul_pow, c1, one_pow]
      · intro i
        simp only [cocyclePow]
        rw [c2, one_pow]
      · intro i j l
        simp only [cocyclePow]
        rw [← mul_pow, c3]
    · refine ⟨?_, ?_, ?_⟩
      · intro i j
        rw [mul_comm]
        exact c1 i j
      · intro i
        have h := c1 i i
        rw [c2, one_mul] at h
        exact h
      · intro i j l
        linear_combination (-(uInv i j * uInv j l)) * c1 i l - (uInv i j * uInv j l * uInv i l) * c3 i j l
          + (uInv i l * u j l * uInv j l) * c1 i j + uInv i l * c1 j l
    · intro s
      simp [IsSection, cocyclePow]
    · intro s t hs ht i j
      show s i * t i = cocyclePow u 0 i j * (s j * t j)
      rw [hs i j, ht i j]
      simp only [cocyclePow]
      linear_combination (s j * t j) * c1 i j
    · intro a b s t hs ht i j
      show s i * t i = cocyclePow u (a + b) i j * (s j * t j)
      rw [hs i j, ht i j]
      simp only [cocyclePow]
      ring
    · intro k c s t hs ht i j
      show c * s i + t i = cocyclePow u k i j * (c * s j + t j)
      rw [hs i j, ht i j]
      ring
    · intro h2 h3 r s t g2 g3 hT
      have key : ∀ i j, g2 i = u i j ^ 4 * g2 j ∧ g3 i = u i j ^ 6 * g3 j := by
        intro i j
        obtain ⟨-, -, -, hg2, hg3⟩ := part1 h2 h3 (u i j) (uInv i j) (r i j) (s i j) (t i j)
          (g2 j) (g3 j) (g2 i) (g3 i) (c1 i j) (hT i j)
        exact ⟨hg2, hg3⟩
      refine ⟨fun i j => (key i j).1, fun i j => (key i j).2, ?_⟩
      intro i j
      show weierstrassDisc (g2 i) (g3 i) = cocyclePow u 12 i j * weierstrassDisc (g2 j) (g3 j)
      rw [(key i j).1, (key i j).2]
      simp only [weierstrassDisc, cocyclePow]
      ring
  · intro R _
    refine ⟨?_, ?_, ?_⟩
    · intro M N tau q h
      simp only [autFactor, mat2Mul, mobiusAct] at h ⊢
      linear_combination (-(M 1 0 * (N 0 0 * tau + N 0 1))) * h
    · intro k lam lamInv w v hl
      have hp : lamInv ^ (2 * k) * lam ^ (2 * k) = 1 := by rw [← mul_pow, mul_comm, hl, one_pow]
      rw [mul_pow]
      linear_combination (w ^ (2 * k) * v) * hp
    · intro M tau q G4 G6
      refine ⟨?_, ?_⟩
      · intro hc
        simp only [IsWeightSection]
        constructor
        · intro h
          apply hc
          linear_combination h
        · intro h
          linear_combination (60 : R) * h
      · intro hc
        simp only [IsWeightSection]
        constructor
        · intro h
          apply hc
          linear_combination h
        · intro h
          linear_combination (140 : R) * h
