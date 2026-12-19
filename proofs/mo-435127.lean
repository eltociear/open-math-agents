import OMAStatements.S_mo_435127
import Mathlib

namespace OMA.P_mo_435127
open OMA.S_mo_435127

theorem val_one {F : Type} [Field F] (v : DVal F) : v.val 1 = 0 := by
  have := v.mul 1 1 one_ne_zero one_ne_zero
  simp at this; omega

theorem val_neg {F : Type} [Field F] (v : DVal F) (z : F) (hz : z ≠ 0) : v.val (-z) = v.val z := by
  have h1 := v.mul (-1) (-1) (by norm_num) (by norm_num)
  rw [show (-1 : F) * -1 = 1 by ring, val_one] at h1
  have h2 := v.mul (-1) z (by norm_num) hz
  rw [show (-1 : F) * z = -z by ring] at h2
  omega

theorem val_add {F : Type} [Field F] (v : DVal F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v.val x < v.val y) : x + y ≠ 0 ∧ v.val (x + y) = v.val x := by
  have := v.sub x (-y) hx (neg_ne_zero.mpr hy) (by rw [val_neg v y hy]; exact h)
  simpa [sub_neg_eq_add] using this

end OMA.P_mo_435127

/-- `R - v` is additive and kills units and `π`, so `R = v` by induction on the valuation. If `e = 1`,
`2 w(r) = v(a)` is even. If `v(a) = 2k`, then `w(r) = e k`; writing a uniformizer `b = x + y r`, both
terms have valuations divisible by `e`, and the strict triangle law (with the norm `b (x - y r)` when
the valuations tie) forces `e ∣ 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_435127.main := by
  intro K L _ _ _ v w π R hπ hvπ hRπ hRu hRm a ha
  have hφ : ∀ x : K, x ≠ 0 → algebraMap K L x ≠ 0 := fun x hx =>
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hx
  have hπi : π⁻¹ ≠ 0 := inv_ne_zero hπ
  have hvπi : v.val π⁻¹ = -1 := by
    have := v.mul π π⁻¹ hπ hπi
    rw [mul_inv_cancel₀ hπ, OMA.P_mo_435127.val_one, hvπ] at this; omega
  have part1 : ∀ n : ℤ, ∀ x : K, x ≠ 0 → v.val x = n → R x = n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x hx h; exact hRu x hx h
    | succ n ih =>
      intro x hx h
      have hx' : x * π⁻¹ ≠ 0 := mul_ne_zero hx hπi
      have h1 := ih (x * π⁻¹) hx' (by rw [v.mul _ _ hx hπi, h, hvπi]; ring)
      have h2 := hRm (x * π⁻¹) π hx' hπ
      rw [mul_assoc, inv_mul_cancel₀ hπ, mul_one] at h2
      rw [h2, h1, hRπ]
    | pred n ih =>
      intro x hx h
      have hx' : x * π ≠ 0 := mul_ne_zero hx hπ
      have h1 := ih (x * π) hx' (by rw [v.mul _ _ hx hπ, h, hvπ]; ring)
      have h2 := hRm x π hx hπ
      rw [h1, hRπ] at h2
      omega
  have hRa : R a = v.val a := part1 _ a ha rfl
  refine ⟨hRa, ?_⟩
  intro r e hr hspan h2 hw2 he hw
  rw [hRa]
  have hr0 : r ≠ 0 := by
    intro h; rw [h] at hr; exact hφ a ha (by rw [← hr]; ring)
  have hwr : 2 * w.val r = e * v.val a := by
    rw [← hw a ha, ← hr, pow_two, w.mul r r hr0 hr0]; ring
  constructor
  · rintro ⟨k, hk⟩
    have hwr' : w.val r = e * k := by rw [hk] at hwr; linarith
    obtain ⟨b, hb0, hb1⟩ := w.uniformizer
    obtain ⟨x, y, hxy⟩ := hspan b
    have hdiv : e ∣ 1 → e = 1 := fun h => by
      have := Int.eq_one_of_dvd_one he.le h; exact this
    apply hdiv
    by_cases hy : y = 0
    · rw [hy, map_zero, zero_mul, add_zero] at hxy
      have hx : x ≠ 0 := by rintro rfl; rw [map_zero] at hxy; exact hb0 hxy
      rw [← hb1, hxy, hw x hx]; exact dvd_mul_right _ _
    by_cases hx : x = 0
    · rw [hx, map_zero, zero_add] at hxy
      rw [← hb1, hxy, w.mul _ _ (hφ y hy) hr0, hw y hy, hwr']
      exact ⟨v.val y + k, by ring⟩
    set X := algebraMap K L x
    set Yr := algebraMap K L y * r
    have hX0 : X ≠ 0 := hφ x hx
    have hY0 : Yr ≠ 0 := mul_ne_zero (hφ y hy) hr0
    have hwX : w.val X = e * v.val x := hw x hx
    have hwY : w.val Yr = e * (v.val y + k) := by
      rw [w.mul _ _ (hφ y hy) hr0, hw y hy, hwr']; ring
    rcases lt_trichotomy (v.val x) (v.val y + k) with hlt | heq | hgt
    · have := (OMA.P_mo_435127.val_add w X Yr hX0 hY0 (by rw [hwX, hwY]; nlinarith)).2
      rw [← hxy, hb1, hwX] at this
      exact ⟨v.val x, by linarith⟩
    · -- tie: w X = w Yr = c
      set c := e * v.val x with hc
      rcases lt_trichotomy c 1 with hc1 | hc1 | hc1
      · -- b' := X - Yr = 2X - b has valuation c
        have h2X : 2 * X ≠ 0 := mul_ne_zero h2 hX0
        have hw2X : w.val (2 * X) = c := by rw [w.mul _ _ h2 hX0, hw2, hwX]; ring
        have hsub := w.sub (2 * X) b h2X hb0 (by rw [hw2X, hb1]; exact hc1)
        have hb' : 2 * X - b = X - Yr := by rw [hxy]; ring
        rw [hb', hw2X] at hsub
        have hprod : b * (X - Yr) = algebraMap K L (x ^ 2 - y ^ 2 * a) := by
          rw [hxy, map_sub, map_mul, map_pow, map_pow, ← hr]; ring
        have hn : x ^ 2 - y ^ 2 * a ≠ 0 := by
          intro h; rw [h, map_zero] at hprod
          exact mul_ne_zero hb0 hsub.1 hprod
        have := w.mul b (X - Yr) hb0 hsub.1
        rw [hprod, hw _ hn, hb1, hsub.2] at this
        exact ⟨v.val (x ^ 2 - y ^ 2 * a) - v.val x, by rw [hc] at this; linarith⟩
      · exact ⟨v.val x, by linarith⟩
      · -- b - X = Yr would have valuation 1 ≠ c
        have hsub := w.sub b X hb0 hX0 (by rw [hb1, hwX]; exact hc1)
        have : b - X = Yr := by rw [hxy]; ring
        rw [this, hwY, hb1, ← heq] at hsub
        exact absurd hsub.2 (by omega)
    · have := (OMA.P_mo_435127.val_add w Yr X hY0 hX0 (by rw [hwX, hwY]; nlinarith)).2
      rw [add_comm, ← hxy, hb1, hwY] at this
      exact ⟨v.val y + k, by linarith⟩
  · rintro rfl
    exact ⟨w.val r, by linarith⟩
