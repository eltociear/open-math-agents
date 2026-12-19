import OMAStatements.S_mo_296894
import Mathlib
namespace OMA.P_mo_296894
open OMA.S_mo_296894

lemma pos (Q : BinQuadForm) (hQ : Q.IsPosDef) (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < Q.eval x y := by
  obtain ⟨hA, hd⟩ := hQ
  unfold BinQuadForm.disc at hd
  unfold BinQuadForm.eval
  have key : 4 * Q.A * (Q.A * x * x + Q.B * x * y + Q.C * y * y) =
      (2 * Q.A * x + Q.B * y) ^ 2 + (4 * Q.A * Q.C - Q.B * Q.B) * y ^ 2 := by ring
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by tauto
    have : 0 < x * x := mul_self_pos.mpr hx
    nlinarith
  · have : 0 < y ^ 2 := by positivity
    have h2 : 0 < (4 * Q.A * Q.C - Q.B * Q.B) * y ^ 2 := mul_pos (by linarith) this
    have h3 : 0 ≤ (2 * Q.A * x + Q.B * y) ^ 2 := sq_nonneg _
    have h4 : 0 < 4 * Q.A * (Q.A * x * x + Q.B * x * y + Q.C * y * y) := by linarith
    by_contra hc
    push Not at hc
    nlinarith

lemma exists_min (Q : BinQuadForm) (hQ : Q.IsPosDef) :
    ∃ p r : ℤ, (p ≠ 0 ∨ r ≠ 0) ∧
      ∀ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) → Q.eval p r ≤ Q.eval x y := by
  classical
  have hex : ∃ m : ℕ, ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ Q.eval x y = m :=
    ⟨(Q.eval 1 0).toNat, 1, 0, Or.inl one_ne_zero,
      (Int.toNat_of_nonneg (pos Q hQ 1 0 (Or.inl one_ne_zero)).le).symm⟩
  obtain ⟨p, r, hne, hpr⟩ := Nat.find_spec hex
  refine ⟨p, r, hne, fun x y hxy => ?_⟩
  by_contra hc
  push Not at hc
  have hp := pos Q hQ x y hxy
  have hlt : (Q.eval x y).toNat < Nat.find hex := by omega
  exact Nat.find_min hex hlt ⟨x, y, hxy, (Int.toNat_of_nonneg hp.le).symm⟩

end OMA.P_mo_296894

open OMA.S_mo_296894 in
/-- Take a minimal nonzero vector (primitive by minimality), extend it to an SL₂ basis and
translate to make the new form reduced; A' = 1 is excluded by hypothesis and A' = 2 forces all
coefficients even, so A' ≥ 3 and the reduced inequalities give 3C' ≤ l + 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_296894.main := by
  intro l hl4 hl0 Q hQ hprim hrep hdisc
  obtain ⟨p, r, hne, hmin⟩ := OMA.P_mo_296894.exists_min Q hQ
  have hposQ := OMA.P_mo_296894.pos Q hQ
  -- primitivity of (p, r)
  have hg : Int.gcd p r = 1 := by
    have hd0 : Int.gcd p r ≠ 0 := by
      intro h0; rw [Int.gcd_eq_zero_iff] at h0; tauto
    obtain ⟨p', hp'⟩ := Int.gcd_dvd_left (a := p) (b := r)
    obtain ⟨r', hr'⟩ := Int.gcd_dvd_right (a := p) (b := r)
    have hd1 : (1 : ℤ) ≤ (Int.gcd p r : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
    generalize hD : (Int.gcd p r : ℤ) = D at hp' hr' hd1
    have hne' : p' ≠ 0 ∨ r' ≠ 0 := by
      rcases hne with h | h
      · left; rintro rfl; simp at hp'; exact h hp'
      · right; rintro rfl; simp at hr'; exact h hr'
    have e : Q.eval p r = D ^ 2 * Q.eval p' r' := by
      rw [hp', hr']; unfold BinQuadForm.eval; ring
    have h1 := hmin p' r' hne'
    have h2 := hposQ p' r' hne'
    have : D ^ 2 ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    have : D ≤ 1 := by nlinarith
    have hD1 : D = 1 := le_antisymm this hd1
    rw [hD1] at hD
    exact_mod_cast hD
  have hbez := Int.gcd_eq_gcd_ab p r
  rw [hg] at hbez
  set s0 := Int.gcdA p r
  set q0 := -Int.gcdB p r
  have hdet0 : p * s0 - q0 * r = 1 := by simp only [q0]; push_cast at hbez; linarith
  -- new form
  set A' := Q.eval p r with hA'
  have hA'pos : 0 < A' := hposQ p r hne
  set B0 := 2 * Q.A * p * q0 + Q.B * (p * s0 + q0 * r) + 2 * Q.C * r * s0 with hB0
  set t := -((B0 + A') / (2 * A'))
  set q := q0 + t * p
  set s := s0 + t * r
  have hdet : p * s - q * r = 1 := by simp only [q, s]; linear_combination hdet0
  set B' := 2 * Q.A * p * q + Q.B * (p * s + q * r) + 2 * Q.C * r * s with hB'
  set C' := Q.eval q s with hC'
  have hBt : B' = B0 + 2 * t * A' := by
    simp only [hB', hB0, q, s, hA', BinQuadForm.eval]; ring
  have hdm := Int.mul_ediv_add_emod (B0 + A') (2 * A')
  have hm0 := Int.emod_nonneg (B0 + A') (by omega : (2 * A') ≠ 0)
  have hm1 := Int.emod_lt_of_pos (B0 + A') (by omega : 0 < 2 * A')
  have hBlo : -A' ≤ B' := by
    rw [hBt]; simp only [t]; nlinarith
  have hBhi : B' ≤ A' := by
    rw [hBt]; simp only [t]; nlinarith
  have hne2 : q ≠ 0 ∨ s ≠ 0 := by
    by_contra hc; push Not at hc; rw [hc.1, hc.2] at hdet; simp at hdet
  have hAC : A' ≤ C' := hmin q s hne2
  have hval : ∀ u v : ℤ, Q.eval (p * u + q * v) (r * u + s * v) = A' * u * u + B' * u * v + C' * v * v := by
    intro u v; simp only [hA', hB', hC', BinQuadForm.eval]; ring
  have hdisc' : B' * B' - 4 * A' * C' = -4 * l := by
    rw [← hdisc]
    have : B' * B' - 4 * A' * C' = (p * s - q * r) ^ 2 * (Q.B * Q.B - 4 * Q.A * Q.C) := by
      simp only [hA', hB', hC', BinQuadForm.eval]; ring
    rw [this, hdet]; unfold BinQuadForm.disc; ring
  have h2B : (2 : ℤ) ∣ B' := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨2 * (A' * C' - l), by linear_combination hdisc'⟩
  obtain ⟨b, hb⟩ := h2B
  have hbl : b * b = A' * C' - l := by
    have : (2 * b) * (2 * b) - 4 * A' * C' = -4 * l := by rw [← hb]; exact hdisc'
    linarith
  have hA1 : A' ≠ 1 := fun h => hrep ⟨p, r, h⟩
  have hA2 : A' ≠ 2 := by
    intro h2
    have hb1 : -1 ≤ b ∧ b ≤ 1 := by constructor <;> omega
    have hbb : b * b = 0 ∨ b * b = 1 := by
      rcases hb1 with ⟨h1, h2⟩
      interval_cases b <;> simp
    have hCe : 2 * C' = l + 1 := by
      rcases hbb with h | h
      · rw [h2] at hbl; omega
      · rw [h2] at hbl; omega
    obtain ⟨c, hc⟩ : (2 : ℤ) ∣ C' := ⟨(l + 1) / 4, by omega⟩
    have ev : ∀ u v : ℤ, (2 : ℤ) ∣ A' * u * u + B' * u * v + C' * v * v := by
      intro u v
      rw [h2, hb, hc]
      exact ⟨u * u + b * u * v + c * v * v, by ring⟩
    have eA : Q.A = Q.eval (p * s + q * (-r)) (r * s + s * (-r)) := by
      have e1 : p * s + q * (-r) = 1 := by linarith
      have e2 : r * s + s * (-r) = 0 := by ring
      rw [e1, e2]; unfold BinQuadForm.eval; ring
    have eC : Q.C = Q.eval (p * (-q) + q * p) (r * (-q) + s * p) := by
      have e1 : p * (-q) + q * p = 0 := by ring
      have e2 : r * (-q) + s * p = 1 := by linarith
      rw [e1, e2]; unfold BinQuadForm.eval; ring
    have eB : Q.A + Q.B + Q.C = Q.eval (p * (s - q) + q * (p - r)) (r * (s - q) + s * (p - r)) := by
      have e1 : p * (s - q) + q * (p - r) = 1 := by linarith
      have e2 : r * (s - q) + s * (p - r) = 1 := by linarith
      rw [e1, e2]; unfold BinQuadForm.eval; ring
    have dA : (2 : ℤ) ∣ Q.A := by rw [eA, hval]; exact ev _ _
    have dC : (2 : ℤ) ∣ Q.C := by rw [eC, hval]; exact ev _ _
    have dABC : (2 : ℤ) ∣ Q.A + Q.B + Q.C := by rw [eB, hval]; exact ev _ _
    have dB : (2 : ℤ) ∣ Q.B := by
      have := dvd_sub (dvd_sub dABC dA) dC
      have e : Q.A + Q.B + Q.C - Q.A - Q.C = Q.B := by ring
      rw [e] at this; exact this
    rcases hprim 2 dA dB dC with h | h <;> norm_num at h
  have hA3 : 3 ≤ A' := by omega
  refine ⟨p, q, r, s, hdet, hA3, hAC, ?_⟩
  have hb2 : 4 * (b * b) ≤ A' * A' := by
    have h1 : 0 ≤ A' - 2 * b := by omega
    have h2 : 0 ≤ A' + 2 * b := by omega
    nlinarith [mul_nonneg h1 h2]
  rcases eq_or_lt_of_le hA3 with h3 | h4
  · have hb1 : -1 ≤ b ∧ b ≤ 1 := by constructor <;> omega
    have : b * b ≤ 1 := by
      rcases hb1 with ⟨h1, h2⟩
      interval_cases b <;> simp
    rw [← h3] at hbl
    linarith only [hbl, this]
  · have hA4 : 4 ≤ A' := by omega
    have k1 := mul_le_mul_of_nonneg_left hAC (by linarith : (0 : ℤ) ≤ A' - 3)
    have k2 := mul_nonneg (by linarith : (0 : ℤ) ≤ A') (by linarith : (0 : ℤ) ≤ A' - 4)
    linarith only [k1, k2, hb2, hbl]
