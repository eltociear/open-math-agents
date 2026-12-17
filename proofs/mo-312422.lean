import OMAStatements.S_mo_312422
import Mathlib

namespace OMA.P_mo_312422
open OMA.S_mo_312422

theorem part1 {A E G : Type} [CommGroup A] [Group E] [Group G]
    (ι : A →* E) (π : E →* G) (s : G → E)
    (hinj : Function.Injective ι) (hc : ∀ a : A, ∀ e : E, ι a * e = e * ι a)
    (hker : ∀ e : E, π e = 1 ↔ ∃ a : A, ι a = e) (hs : ∀ g : G, π (s g) = g) :
    ∃ (ω : G → G → A) (β : E → A),
        (∀ g h : G, s g * s h = ι (ω g h) * s (g * h)) ∧
        IsTwoCocycle ω ∧
        (∀ x : E, x = ι (β x) * s (π x)) ∧
        (∀ x y : E, ω (π x) (π y) = twoCoboundary β x y) := by
  have hω : ∀ g h, ∃ a, ι a = s g * s h * (s (g * h))⁻¹ := by
    intro g h; apply (hker _).1; simp [map_mul, map_inv, hs]
  choose ω hω using hω
  have hβ : ∀ x, ∃ a, ι a = x * (s (π x))⁻¹ := by
    intro x; apply (hker _).1; simp [map_mul, map_inv, hs]
  choose β hβ using hβ
  have e : ∀ g h, s g * s h = ι (ω g h) * s (g * h) := by intro g h; rw [hω]; group
  have hb : ∀ x, x = ι (β x) * s (π x) := by intro x; rw [hβ]; group
  refine ⟨ω, β, e, ?_, hb, ?_⟩
  · intro x y z
    have key : ι (ω y z) * ι (ω x (y * z)) * s (x * (y * z)) =
        ι (ω (x * y) z) * ι (ω x y) * s (x * (y * z)) := by
      calc ι (ω y z) * ι (ω x (y * z)) * s (x * (y * z))
          = ι (ω y z) * (s x * s (y * z)) := by rw [mul_assoc, ← e]
        _ = s x * (ι (ω y z) * s (y * z)) := by rw [← mul_assoc, hc, mul_assoc]
        _ = s x * (s y * s z) := by rw [← e]
        _ = (s x * s y) * s z := by rw [mul_assoc]
        _ = ι (ω x y) * s (x * y) * s z := by rw [e]
        _ = ι (ω x y) * (ι (ω (x * y) z) * s (x * y * z)) := by rw [mul_assoc, e]
        _ = ι (ω (x * y) z) * ι (ω x y) * s (x * (y * z)) := by
          rw [mul_assoc x y z, ← mul_assoc (ι (ω x y)), ← map_mul, ← map_mul, mul_comm (ω x y)]
    have := mul_right_cancel key
    apply hinj
    rw [map_mul, map_mul]; exact this
  · intro x y
    have key : ι (β x * β y * ω (π x) (π y)) * s (π (x * y)) = ι (β (x * y)) * s (π (x * y)) := by
      calc ι (β x * β y * ω (π x) (π y)) * s (π (x * y))
          = ι (β x) * ι (β y) * (ι (ω (π x) (π y)) * s (π x * π y)) := by
            rw [map_mul π x y, map_mul ι, map_mul ι, mul_assoc]
        _ = ι (β x) * ι (β y) * (s (π x) * s (π y)) := by rw [← e]
        _ = ι (β x) * (ι (β y) * s (π x)) * s (π y) := by group
        _ = ι (β x) * (s (π x) * ι (β y)) * s (π y) := by rw [hc (β y) (s (π x))]
        _ = (ι (β x) * s (π x)) * (ι (β y) * s (π y)) := by group
        _ = x * y := by rw [← hb x, ← hb y]
        _ = ι (β (x * y)) * s (π (x * y)) := hb (x * y)
    have h := hinj (mul_right_cancel key)
    unfold twoCoboundary
    rw [← h]
    calc ω (π x) (π y) = ω (π x) (π y) * (β x * β y) * (β x * β y)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = β x * β y * ω (π x) (π y) * (β x)⁻¹ * (β y)⁻¹ := by
        rw [mul_inv_rev, mul_comm (ω (π x) (π y)), mul_assoc (β x * β y * ω (π x) (π y)),
          mul_comm (β y)⁻¹]

theorem notMem (j : ℕ) (hj : 2 ≤ j) (hm : ∀ m : ℕ, j ≠ 2 ^ m + 1) :
    Ideal.Quotient.mk quillenSpinIdeal (swClass j) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro hmem
  let f : MvPolynomial ℕ (ZMod 2) →+* ZMod 2 :=
    MvPolynomial.eval (fun i => if i = j then 1 else 0)
  have hle : quillenSpinIdeal ≤ RingHom.ker f := by
    unfold quillenSpinIdeal
    rw [Ideal.span_le]
    rintro p ⟨m, rfl⟩
    have h2 : 2 ^ m + 1 = (2 ^ m - 1) + 2 := by have := Nat.one_le_two_pow (n := m); omega
    simp only [SetLike.mem_coe, RingHom.mem_ker]
    rw [h2]
    simp only [swClass, f, MvPolynomial.eval_X]
    rw [if_neg]
    intro h; exact hm m (by omega)
  have := hle hmem
  rw [RingHom.mem_ker] at this
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  simp [swClass, f] at this

end OMA.P_mo_312422

open OMA.S_mo_312422 OMA.P_mo_312422 in
/-- Choice of factor set and section coordinates; finite decide checks; Wu sums expanded; evaluation map shows X_j outside Quillen's ideal. -/
theorem OMA.solution : type_of% @OMA.S_mo_312422.main := by
  refine ⟨@part1, ⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩,
    ⟨notMem, notMem 4 (by norm_num) ?_, notMem 6 (by norm_num) ?_, notMem 7 (by norm_num) ?_,
      notMem 8 (by norm_num) ?_⟩⟩
  · unfold zmod2Cocycle; decide
  · unfold zmod2Cocycle; decide
  · refine ⟨fun x => if x = 2 ∨ x = 3 then 1 else 0, ?_⟩
    unfold zmod2Cocycle; decide +kernel
  · simp [wuSq, Finset.sum_range_succ, swClass]
  · simp [wuSq, Finset.sum_range_succ, swClass]
  · simp [wuSq, Finset.sum_range_succ, swClass]
  · intro S _ φ h2 hw
    have h3 : φ (swClass 3) = 0 := by
      have := hw 1 2 h2
      rwa [show wuSq 1 2 = swClass 3 by simp [wuSq, Finset.sum_range_succ, swClass]] at this
    have h5 : φ (swClass 5) = 0 := by
      have := hw 2 3 h3
      rw [show wuSq 2 3 = swClass 2 * swClass 3 + swClass 5 by
        simp [wuSq, Finset.sum_range_succ, swClass]] at this
      simpa [map_add, map_mul, h2, h3] using this
    have h9 : φ (swClass 9) = 0 := by
      have := hw 4 5 h5
      rw [show wuSq 4 5 = swClass 4 * swClass 5 + swClass 3 * swClass 6 + swClass 2 * swClass 7
          + swClass 9 by simp [wuSq, Finset.sum_range_succ, swClass]] at this
      simpa [map_add, map_mul, h2, h3, h5] using this
    exact ⟨h2, h3, h5, h9⟩
  all_goals
    intro m h
    rcases m with _ | _ | _ | m
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · have : 2 ^ (m + 3) ≥ 8 := by
        calc 2 ^ (m + 3) = 2 ^ m * 8 := by ring
          _ ≥ 1 * 8 := Nat.mul_le_mul_right 8 (Nat.one_le_two_pow)
          _ = 8 := by norm_num
      omega
