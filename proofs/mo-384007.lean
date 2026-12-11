import OMAStatements.S_mo_384007
import Mathlib

namespace OMA.Sol384007
open OMA.S_mo_384007

theorem pb_mono (a b : ℕ) (h : a ≤ b) : pluckerBound a ≤ pluckerBound b := by
  unfold pluckerBound
  exact Nat.mul_le_mul h (by omega)

theorem pb_add (a b : ℕ) : pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
  unfold pluckerBound
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e1 : a + 1 - 1 = a := by omega
  have e2 : b + 1 - 1 = b := by omega
  have e3 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  rw [e1, e2, e3]
  nlinarith

theorem pb_list (ds : List ℕ) : (ds.map pluckerBound).sum ≤ pluckerBound ds.sum := by
  induction ds with
  | nil => simp [pluckerBound]
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (pb_add _ _)

end OMA.Sol384007

/-- The discriminant identities are polynomial identities (`ring`); a binary quadratic is
degenerate iff its 2×2 Gram matrix has a nonzero kernel vector (explicit adjugate vector);
Plücker bounds are monotone and superadditive Nat arithmetic; in characteristic `p`,
`(p+1) = 1` and Frobenius is additive. -/
theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  open OMA.S_mo_384007 OMA.Sol384007 in
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, pb_list, ?_⟩, ?_⟩
  · intro R _ α β γ δ b00 b01 b11
    simp only [gl2ActSym2, quadricHurwitz, binQuadDisc, quadricRestrict]; ring
  · intro K _ h2 b00 b01 b11
    simp only [quadricHurwitz, binQuadDisc, quadricRestrict]
    constructor
    · intro h
      have hd : b01 * b01 - b00 * b11 = 0 := by
        have : (4 : K) * (b01 * b01 - b00 * b11) = 0 := by linear_combination h
        have h4 : (4 : K) ≠ 0 := by
          have : (4 : K) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        exact (mul_eq_zero.mp this).resolve_left h4
      by_cases hz : b01 = 0 ∧ b00 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩ <;> simp [hz.1, hz.2]
      · refine ⟨b01, -b00, ?_, ?_, ?_⟩
        · by_contra hc; push_neg at hc; exact hz ⟨hc.1, by simpa using hc.2⟩
        · ring
        · linear_combination 2 * hd
    · rintro ⟨u, v, huv, h1, h2'⟩
      have e1 : b00 * u + b01 * v = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h h2
        · exact h
      have e2 : b01 * u + b11 * v = 0 := by
        rcases mul_eq_zero.mp h2' with h | h
        · exact absurd h h2
        · exact h
      have du : (b00 * b11 - b01 * b01) * u = 0 := by linear_combination b11 * e1 - b01 * e2
      have dv : (b00 * b11 - b01 * b01) * v = 0 := by linear_combination b00 * e2 - b01 * e1
      have hd : b00 * b11 - b01 * b01 = 0 := by
        rcases huv with hu | hv
        · exact (mul_eq_zero.mp du).resolve_right hu
        · exact (mul_eq_zero.mp dv).resolve_right hv
      linear_combination (-4) * hd
  · intro K _ α β γ δ f
    obtain ⟨c0, c1, c2, c3⟩ := f
    simp only [binCubicDisc, gl2ActCubic]; ring
  · intro R _ p q r s
    simp only [binCubicDisc, cubicWithDoubleRoot]; ring
  · intro δ g hδ hg
    unfold pluckerBound
    obtain ⟨e, rfl⟩ : ∃ e, δ = e + 1 := ⟨δ - 1, by omega⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp at hg ⊢; omega
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    have a1 : f + 1 + 1 - 1 = f + 1 := by omega
    have a2 : f + 1 + 1 - 2 = f := by omega
    rw [a1, a2] at hg; rw [a1]
    have a3 : 2 * (f + 1 + 1) + 2 * g - 2 = 2 * f + 2 + 2 * g := by omega
    rw [a3]
    nlinarith
  · intro r d δ h
    refine ⟨pb_mono _ _ h, ?_⟩
    unfold bertiniMatrixDegreeBound
    exact Nat.mul_le_mul_left _ (pb_mono _ _ h)
  · intro K _ p hp hc x y z
    have hp1 : ((p + 1 : ℕ) : K) = 1 := by
      push_cast; rw [CharP.cast_eq_zero K p, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · simp only [fermatGrad, hp1, one_mul]
    · intro h
      simp only [fermatForm] at h ⊢
      have : (x ^ p) ^ (p + 1) + (y ^ p) ^ (p + 1) + (z ^ p) ^ (p + 1) =
          (x ^ (p + 1) + y ^ (p + 1) + z ^ (p + 1)) ^ p := by
        rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          ← pow_mul, ← pow_mul, mul_comm p (p + 1)]
      rw [this, h, zero_pow hp.out.ne_zero]
    · unfold pluckerBound
      have := hp.out.two_le
      rw [Nat.add_sub_cancel]
      nlinarith
