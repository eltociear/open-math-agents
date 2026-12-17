import OMAStatements.S_mo_371893
import Mathlib

namespace OMA.P_mo_371893
open OMA.S_mo_371893

theorem part1 (G : Type) [Group G] (V : Type) [AddCommGroup V]
       (act : G → V → V)
       (h1 : ∀ v, act 1 v = v)
       (hmul : ∀ g h v, act (g * h) v = act g (act h v))
       (hadd : ∀ g v w, act g (v + w) = act g v + act g w)
       (hfree : ∀ g v, act g v = v → g = 1 ∨ v = 0)
       (hV : ∃ v : V, v ≠ 0) :
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v) ∧
       (∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂) ∧
       (∀ g : G, g * g = 1 → g ≠ 1 → ∀ h : G, h * g * h⁻¹ = g) := by
  have neg : ∀ g : G, g * g = 1 → g ≠ 1 → ∀ v : V, act g v = -v := by
    intro g hg hne v
    have hw : act g (v + act g v) = v + act g v := by
      rw [hadd, ← hmul, hg, h1, add_comm]
    rcases hfree g _ hw with h | h
    · exact absurd h hne
    · exact eq_neg_of_add_eq_zero_right h
  have uniq : ∀ g₁ g₂ : G, g₁ * g₁ = 1 → g₁ ≠ 1 → g₂ * g₂ = 1 → g₂ ≠ 1 → g₁ = g₂ := by
    intro g₁ g₂ h1' hn1 h2' hn2
    obtain ⟨v, hv⟩ := hV
    have : act (g₂ * g₁) v = v := by
      rw [hmul, neg g₁ h1' hn1, neg g₂ h2' hn2 (-v), neg_neg]
    rcases hfree _ v this with h | h
    · have : g₂ = g₁⁻¹ := eq_inv_of_mul_eq_one_left h
      rw [this, inv_eq_of_mul_eq_one_left h1']
    · exact absurd h hv
  refine ⟨neg, uniq, ?_⟩
  intro g hg hne h
  apply uniq _ _ _ _ hg hne
  · simp [mul_assoc, ← mul_assoc g⁻¹ g, hg]
    rw [← mul_assoc g, hg]; simp
  · intro heq
    apply hne
    have : g = h⁻¹ * (h * g * h⁻¹) * h := by group
    rw [this, heq]; group

theorem fixed {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q x : K × K × K × K) (h : quatMul q x = x) : q = (1, 0, 0, 0) ∨ x = (0, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨x1, x2, x3, x4⟩ := x
  simp only [quatMul, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have key : ((a-1)*(a-1) + b*b + c*c + d*d) * (x1*x1 + x2*x2 + x3*x3 + x4*x4) = 0 := by
    linear_combination
      ((a * x1 - b * x2 - c * x3 - d * x4) - x1) * e1 +
      ((a * x2 + b * x1 + c * x4 - d * x3) - x2) * e2 +
      ((a * x3 - b * x4 + c * x1 + d * x2) - x3) * e3 +
      ((a * x4 + b * x3 - c * x2 + d * x1) - x4) * e4
  rcases mul_eq_zero.mp key with h | h
  · left
    have h1 : (a-1)*(a-1) = 0 := by linarith [mul_self_nonneg (a-1), mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have h2 : b*b = 0 := by linarith [mul_self_nonneg (a-1), mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have h3 : c*c = 0 := by linarith [mul_self_nonneg (a-1), mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    have h4 : d*d = 0 := by linarith [mul_self_nonneg (a-1), mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
    simp only [mul_self_eq_zero] at h1 h2 h3 h4
    simp only [Prod.mk.injEq]
    exact ⟨by linear_combination h1, h2, h3, h4⟩
  · right
    have h1 : x1*x1 = 0 := by linarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3, mul_self_nonneg x4]
    have h2 : x2*x2 = 0 := by linarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3, mul_self_nonneg x4]
    have h3 : x3*x3 = 0 := by linarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3, mul_self_nonneg x4]
    have h4 : x4*x4 = 0 := by linarith [mul_self_nonneg x1, mul_self_nonneg x2, mul_self_nonneg x3, mul_self_nonneg x4]
    simp only [mul_self_eq_zero] at h1 h2 h3 h4
    simp only [Prod.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩

theorem sqrt1 {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : K × K × K × K) (h : quatMul q q = (1, 0, 0, 0)) (hne : q ≠ (1, 0, 0, 0)) :
    q = (-1, 0, 0, 0) := by
  obtain ⟨a, b, c, d⟩ := q
  simp only [quatMul, Prod.mk.injEq] at h hne ⊢
  obtain ⟨e1, e2, e3, e4⟩ := h
  by_cases ha : a = 0
  · subst ha
    nlinarith [mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
  · have hb : b = 0 := by
      have : (2 * a) * b = 0 := by linear_combination e2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) ha
      · exact h
    have hc : c = 0 := by
      have : (2 * a) * c = 0 := by linear_combination e3
      rcases mul_eq_zero.mp this with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) ha
      · exact h
    have hd : d = 0 := by
      have : (2 * a) * d = 0 := by linear_combination e4
      rcases mul_eq_zero.mp this with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) ha
      · exact h
    subst hb hc hd
    have : (a - 1) * (a + 1) = 0 := by linear_combination e1
    rcases mul_eq_zero.mp this with h | h
    · exact (hne (by rw [show a = 1 by linear_combination h])).elim
    · exact ⟨by linear_combination h, rfl, rfl, rfl⟩

end OMA.P_mo_371893

open OMA.P_mo_371893 OMA.S_mo_371893 in
/-- Free actions force an involution to act by -1 (so it is unique and central); quaternion
identities by ring, freeness via the multiplicative four-square norm. -/
theorem OMA.solution : type_of% @OMA.S_mo_371893.main := by
  refine ⟨fun G _ V _ act h1 hmul hadd hfree hV => part1 G V act h1 hmul hadd hfree hV,
    fun K _ _ _ => ⟨?_, ?_, fixed, sqrt1⟩, ?_⟩
  · intro p q r; simp only [quatMul, Prod.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · intro p q; simp only [quatMul, quatNorm]; ring
  · intro X φ φi g hl hr
    simp only
    refine ⟨fun x => ?_, ?_, fun y hy hg => hy (by rw [hg, hr])⟩
    · rw [hl]
      constructor
      · intro h; have := congrArg φi h; rwa [hl, hl] at this
      · intro h; rw [h]
    · constructor
      · intro h y hy
        apply h (φi y)
        have := congrArg φi hy; rwa [hl] at this
      · intro h x hx
        apply h (φ x); rw [hl, hx]
