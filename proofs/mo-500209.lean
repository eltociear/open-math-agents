import OMAStatements.S_mo_500209
import Mathlib
namespace OMA.P_mo_500209

lemma sq_zero (c : ℕ) (hc : ¬ IsSquare (c : ℚ)) (a b : ℚ) (h : a * a = c * (b * b)) : b = 0 := by
  by_contra hb
  apply hc
  refine ⟨a / b, ?_⟩
  field_simp
  linarith

lemma ns2 : ¬ IsSquare ((2 : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]; decide +kernel
lemma ns3 : ¬ IsSquare ((3 : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]; decide +kernel
lemma ns6 : ¬ IsSquare ((6 : ℕ) : ℚ) := by
  rw [Rat.isSquare_natCast_iff]; decide +kernel

end OMA.P_mo_500209

open OMA.P_mo_500209 in
/-- Witnesses for the first part; irrationality of √2, √3, √6 for the second; plug suitable integer points into the nonnegative form for the third. -/
theorem OMA.solution : type_of% @OMA.S_mo_500209.main := by
  refine ⟨⟨0, 1, by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro p q h
    rcases h with ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩ | ⟨r, s, h1, h2⟩
    · exact ⟨sq_zero 3 ns3 (3*s) p (by push_cast; linarith),
        sq_zero 3 ns3 r q (by push_cast; linarith)⟩
    · exact ⟨sq_zero 2 ns2 (1*s) p (by push_cast; linarith),
        sq_zero 2 ns2 r q (by push_cast; linarith)⟩
    · exact ⟨sq_zero 6 ns6 (3*s) p (by push_cast; linarith),
        sq_zero 6 ns6 r q (by push_cast; linarith)⟩
  · intro a b m n D hD
    have h : ∀ x y z : ℤ, 0 ≤ a*(x*x+y*y) + b*z*z - 2*z*(m*x+n*y) := by
      intro x y z
      have := hD x y z
      have h0 : (0 : ℤ) ≤ (D x y z : ℤ) := Int.natCast_nonneg _
      rw [this] at h0
      unfold OMA.S_mo_500209.degree at h0
      linarith
    have ha : 0 ≤ a := by have := h 1 0 0; linarith
    rcases ha.lt_or_eq with ha | ha
    · have := h m n a
      nlinarith
    · subst ha
      have hmn : m*m + n*n = 0 := by
        by_contra hne
        have hpos : 0 < m*m+n*n := lt_of_le_of_ne (by nlinarith) (Ne.symm hne)
        have := h (m*(|b|+1)) (n*(|b|+1)) 1
        have hb : b ≤ |b| := le_abs_self b
        have hb0 : 0 ≤ |b| := abs_nonneg b
        nlinarith
      nlinarith
