import OMAStatements.S_mo_486709
import Mathlib

namespace OMA.P_mo_486709
open OMA.S_mo_486709

theorem ext3 {K : Type} (f g : Fin 3 → K) (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2

theorem ext4 {K : Type} (f g : Fin 4 → K) (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3

section defs
variable {K : Type} [CommRing K]

theorem cr_0 (u v : Fin 3 → K) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
theorem cr_1 (u v : Fin 3 → K) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
theorem cr_2 (u v : Fin 3 → K) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

theorem i4_0 (a b c t : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c t X Y 0 = c * (X 1 * Y 2 - Y 1 * X 2) := rfl
theorem i4_1 (a b c t : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c t X Y 1 =
      -(X 0 * Y 2 - Y 0 * X 2) + a * (X 3 * Y 1 - Y 3 * X 1) - b * (X 3 * Y 2 - Y 3 * X 2) := rfl
theorem i4_2 (a b c t : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c t X Y 2 =
      (X 0 * Y 1 - Y 0 * X 1) + b * (X 3 * Y 1 - Y 3 * X 1) + a * (X 3 * Y 2 - Y 3 * X 2) := rfl
theorem i4_3 (a b c t : K) (X Y : Fin 4 → K) :
    iso4Bracket a b c t X Y 3 = t * (X 1 * Y 2 - Y 1 * X 2) := rfl

theorem bv_0 (α : K) (X Y : Fin 3 → K) : bianchiVBracket α X Y 0 = 0 := rfl
theorem bv_1 (α : K) (X Y : Fin 3 → K) :
    bianchiVBracket α X Y 1 = α * (X 0 * Y 1 - Y 0 * X 1) := rfl
theorem bv_2 (α : K) (X Y : Fin 3 → K) :
    bianchiVBracket α X Y 2 = α * (X 0 * Y 2 - Y 0 * X 2) := rfl

theorem cross_lie : isLieAlgebra (cross3 (K := K)) := by
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩ <;>
  apply ext3 <;>
  simp only [cr_0, cr_1, cr_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
  ring

theorem bv_lie (α : K) : isLieAlgebra (bianchiVBracket α) := by
  refine ⟨⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩,
    fun X => ?_, fun X Y Z => ?_⟩ <;>
  apply ext3 <;>
  simp only [bv_0, bv_1, bv_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
  ring

theorem i4_bilin (a b c t : K) : isBilinearOp (iso4Bracket a b c t) := by
  refine ⟨fun X => ⟨fun Y Z => ?_, fun c Y => ?_⟩, fun Y => ⟨fun X Z => ?_, fun c X => ?_⟩⟩ <;>
  apply ext4 <;>
  simp only [i4_0, i4_1, i4_2, i4_3, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
  ring

theorem i4_alt (a b c t : K) (X : Fin 4 → K) : iso4Bracket a b c t X X = 0 := by
  apply ext4 <;>
  simp only [i4_0, i4_1, i4_2, i4_3, Pi.zero_apply] <;>
  ring

theorem i4_jac_a (b c t : K) (X Y Z : Fin 4 → K) :
    iso4Bracket 0 b c t (iso4Bracket 0 b c t X Y) Z +
      iso4Bracket 0 b c t (iso4Bracket 0 b c t Y Z) X +
      iso4Bracket 0 b c t (iso4Bracket 0 b c t Z X) Y = 0 := by
  apply ext4 <;>
  simp only [i4_0, i4_1, i4_2, i4_3, Pi.add_apply, Pi.zero_apply] <;>
  ring

theorem i4_jac_c (a b : K) (X Y Z : Fin 4 → K) :
    iso4Bracket a b 0 0 (iso4Bracket a b 0 0 X Y) Z +
      iso4Bracket a b 0 0 (iso4Bracket a b 0 0 Y Z) X +
      iso4Bracket a b 0 0 (iso4Bracket a b 0 0 Z X) Y = 0 := by
  apply ext4 <;>
  simp only [i4_0, i4_1, i4_2, i4_3, Pi.add_apply, Pi.zero_apply] <;>
  ring

/-- A vector of `K^3` given by its coordinates. -/
def vec3 (l0 l1 l2 : K) : Fin 3 → K :=
  fun i => if i.val = 0 then l0 else if i.val = 1 then l1 else l2

theorem comp_of (a b c t l0 l1 l2 : K) (h1 : c = -(l0 * l0) - l1 * l1 + l2 * t)
    (h2 : a * l0 + l1 * (l2 + b) = 0) (h3 : -(l0 * (l2 + b)) + a * l1 = 0) :
    isComplementarySubalgebra (iso4Bracket a b c t) (vec3 l0 l1 l2) := by
  intro X Y hX hY
  change X 0 = l0 * X 1 + l1 * X 2 + l2 * X 3 at hX
  change Y 0 = l0 * Y 1 + l1 * Y 2 + l2 * Y 3 at hY
  change iso4Bracket a b c t X Y 0 = l0 * iso4Bracket a b c t X Y 1 +
    l1 * iso4Bracket a b c t X Y 2 + l2 * iso4Bracket a b c t X Y 3
  rw [i4_0, i4_1, i4_2, i4_3, hX, hY]
  linear_combination (X 1 * Y 2 - Y 1 * X 2) * h1 - (X 3 * Y 1 - Y 3 * X 1) * h2 -
    (X 3 * Y 2 - Y 3 * X 2) * h3

end defs

section fld
variable {K : Type} [Field K]

theorem to_0 (r b : K) (X : Fin 4 → K) : (iso4ToSO3Add r b X).1 0 = X 0 + b * X 3 := rfl
theorem to_1 (r b : K) (X : Fin 4 → K) : (iso4ToSO3Add r b X).1 1 = r * X 1 := rfl
theorem to_2 (r b : K) (X : Fin 4 → K) : (iso4ToSO3Add r b X).1 2 = r * X 2 := rfl
theorem to_s (r b : K) (X : Fin 4 → K) : (iso4ToSO3Add r b X).2 = X 3 := rfl
theorem fr_0 (r b : K) (p : (Fin 3 → K) × K) : so3AddToIso4 r b p 0 = p.1 0 - b * p.2 := rfl
theorem fr_1 (r b : K) (p : (Fin 3 → K) × K) : so3AddToIso4 r b p 1 = r⁻¹ * p.1 1 := rfl
theorem fr_2 (r b : K) (p : (Fin 3 → K) × K) : so3AddToIso4 r b p 2 = r⁻¹ * p.1 2 := rfl
theorem fr_3 (r b : K) (p : (Fin 3 → K) × K) : so3AddToIso4 r b p 3 = p.2 := rfl

end fld

section ordered
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem cross_ne (u v : Fin 3 → K)
    (h : ∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) : cross3 u v ≠ 0 := by
  intro hw
  have w0 : u 1 * v 2 - u 2 * v 1 = 0 := congrFun hw 0
  have w1 : u 2 * v 0 - u 0 * v 2 = 0 := congrFun hw 1
  have w2 : u 0 * v 1 - u 1 * v 0 = 0 := congrFun hw 2
  have k0 := h (v 0) (-u 0) (by
    apply ext3 <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    first | ring1 | linear_combination w0 | linear_combination -w0 | linear_combination w1 |
      linear_combination -w1 | linear_combination w2 | linear_combination -w2)
  have k1 := h (v 1) (-u 1) (by
    apply ext3 <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    first | ring1 | linear_combination w0 | linear_combination -w0 | linear_combination w1 |
      linear_combination -w1 | linear_combination w2)
  have k2 := h (v 2) (-u 2) (by
    apply ext3 <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;>
    first | ring1 | linear_combination w0 | linear_combination -w0 | linear_combination w1 |
      linear_combination -w1)
  have hu0 : u 0 = 0 := neg_eq_zero.mp k0.2
  have hu1 : u 1 = 0 := neg_eq_zero.mp k1.2
  have hu2 : u 2 = 0 := neg_eq_zero.mp k2.2
  have k := h 1 0 (by
    apply ext3 <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu0, hu1, hu2] <;>
    ring1)
  exact one_ne_zero k.1

theorem part1 (u v : Fin 3 → K)
    (h : ∀ c1 c2 : K, c1 • u + c2 • v = 0 → c1 = 0 ∧ c2 = 0) :
    cross3 u v ≠ 0 ∧
      ∀ c1 c2 c3 : K, c1 • u + c2 • v + c3 • cross3 u v = 0 → c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  refine ⟨cross_ne u v h, fun c1 c2 c3 h3 => ?_⟩
  have e0 : c1 * u 0 + c2 * v 0 + c3 * (u 1 * v 2 - u 2 * v 1) = 0 := congrFun h3 0
  have e1 : c1 * u 1 + c2 * v 1 + c3 * (u 2 * v 0 - u 0 * v 2) = 0 := congrFun h3 1
  have e2 : c1 * u 2 + c2 * v 2 + c3 * (u 0 * v 1 - u 1 * v 0) = 0 := congrFun h3 2
  have hS : c3 * ((u 1 * v 2 - u 2 * v 1) * (u 1 * v 2 - u 2 * v 1) +
      (u 2 * v 0 - u 0 * v 2) * (u 2 * v 0 - u 0 * v 2) +
      (u 0 * v 1 - u 1 * v 0) * (u 0 * v 1 - u 1 * v 0)) = 0 := by
    linear_combination (u 1 * v 2 - u 2 * v 1) * e0 + (u 2 * v 0 - u 0 * v 2) * e1 +
      (u 0 * v 1 - u 1 * v 0) * e2
  have hc3 : c3 = 0 := by
    rcases mul_eq_zero.mp hS with h0 | h0
    · exact h0
    · exfalso
      have a0 := mul_self_nonneg (u 1 * v 2 - u 2 * v 1)
      have a1 := mul_self_nonneg (u 2 * v 0 - u 0 * v 2)
      have a2 := mul_self_nonneg (u 0 * v 1 - u 1 * v 0)
      have z0 : u 1 * v 2 - u 2 * v 1 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) a0)
      have z1 : u 2 * v 0 - u 0 * v 2 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) a1)
      have z2 : u 0 * v 1 - u 1 * v 0 = 0 := mul_self_eq_zero.mp (le_antisymm (by linarith) a2)
      exact cross_ne u v h (ext3 _ _ z0 z1 z2)
  have h12 : c1 • u + c2 • v = 0 := by
    rw [hc3, zero_smul, add_zero] at h3
    exact h3
  exact ⟨(h c1 c2 h12).1, (h c1 c2 h12).2, hc3⟩

theorem lc_0 (α : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket α) X Y 0 = α * (X 1 * Y 1 + X 2 * Y 2) := by
  simp [leviCivita3, dot, stdBasis, Fin.sum_univ_three, bv_0, bv_1, bv_2]
  ring

theorem lc_1 (α : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket α) X Y 1 = -(α * X 1 * Y 0) := by
  simp [leviCivita3, dot, stdBasis, Fin.sum_univ_three, bv_0, bv_1, bv_2]
  ring

theorem lc_2 (α : K) (X Y : Fin 3 → K) :
    leviCivita3 (bianchiVBracket α) X Y 2 = -(α * X 2 * Y 0) := by
  simp [leviCivita3, dot, stdBasis, Fin.sum_univ_three, bv_0, bv_1, bv_2]
  ring

theorem curv (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket α) X Y Y) X =
      -(α * α) * (dot X X * dot Y Y - dot X Y * dot X Y) := by
  simp only [dot, Fin.sum_univ_three, riemannCurv3, Pi.sub_apply, lc_0, lc_1, lc_2, bv_1, bv_2]
  ring

theorem curv_le (α : K) (X Y : Fin 3 → K) :
    dot (riemannCurv3 (bianchiVBracket α) X Y Y) X ≤ 0 := by
  rw [curv]
  have hL : 0 ≤ dot X X * dot Y Y - dot X Y * dot X Y := by
    simp only [dot, Fin.sum_univ_three]
    nlinarith [sq_nonneg (X 0 * Y 1 - X 1 * Y 0), sq_nonneg (X 0 * Y 2 - X 2 * Y 0),
      sq_nonneg (X 1 * Y 2 - X 2 * Y 1)]
  nlinarith [mul_nonneg (mul_self_nonneg α) hL]

theorem part2 (a b c tau : K) :
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 1) = stdBasis 2 ∧
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 2) = -stdBasis 1 ∧
    iso4Bracket a b c tau (stdBasis 0) (stdBasis 3) = 0 ∧
    (isLieAlgebra (iso4Bracket a b c tau) ↔ a * c = 0 ∧ a * tau = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply ext4 <;> simp [i4_0, i4_1, i4_2, i4_3, stdBasis]
  · apply ext4 <;> simp [i4_0, i4_1, i4_2, i4_3, stdBasis]
  · apply ext4 <;> simp [i4_0, i4_1, i4_2, i4_3, stdBasis]
  · rintro ⟨_, _, hJ⟩
    have h := hJ (stdBasis 1) (stdBasis 2) (stdBasis 3)
    have j0 : (iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 1) (stdBasis 2)) (stdBasis 3) +
        iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 2) (stdBasis 3)) (stdBasis 1) +
        iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 3) (stdBasis 1)) (stdBasis 2)) 0 =
        2 * (a * c) := by
      simp [i4_0, i4_1, i4_2, stdBasis]
      ring
    have j3 : (iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 1) (stdBasis 2)) (stdBasis 3) +
        iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 2) (stdBasis 3)) (stdBasis 1) +
        iso4Bracket a b c tau (iso4Bracket a b c tau (stdBasis 3) (stdBasis 1)) (stdBasis 2)) 3 =
        2 * (a * tau) := by
      simp [i4_1, i4_2, i4_3, stdBasis]
      ring
    rw [h] at j0 j3
    have t2 : (2 : K) ≠ 0 := two_ne_zero
    exact ⟨(mul_eq_zero.mp j0.symm).resolve_left t2, (mul_eq_zero.mp j3.symm).resolve_left t2⟩
  · rintro ⟨hac, hat⟩
    refine ⟨i4_bilin a b c tau, i4_alt a b c tau, ?_⟩
    rcases mul_eq_zero.mp hac with ha | hc
    · subst ha; exact i4_jac_a b c tau
    · rcases mul_eq_zero.mp hat with ha | ht
      · subst ha; exact i4_jac_a b c tau
      · subst hc; subst ht; exact i4_jac_c a b


theorem part3 (a b c tau : K) (hac : a * c = 0) :
    (0 < c → tau = 0 → ∀ lam : Fin 3 → K, ¬ isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
    (∀ r : K, r ≠ 0 → c = r * r → tau = 0 →
      (∀ X, so3AddToIso4 r b (iso4ToSO3Add r b X) = X) ∧
      (∀ p, iso4ToSO3Add r b (so3AddToIso4 r b p) = p) ∧
      (∀ X Y, iso4ToSO3Add r b (iso4Bracket a b c tau X Y) =
        (cross3 (iso4ToSO3Add r b X).1 (iso4ToSO3Add r b Y).1, 0))) ∧
    ((c = 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
     (tau ≠ 0 → ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam) ∧
     (∀ r : K, c = -(r * r) → tau = 0 →
       ∃ lam, isComplementarySubalgebra (iso4Bracket a b c tau) lam)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hc ht lam hcomp
    subst ht
    have hX : inGraphSubspace lam
        (fun i : Fin 4 => if i.val = 0 then lam 0 else if i.val = 1 then 1 else 0) := by
      show lam 0 = lam 0 * 1 + lam 1 * 0 + lam 2 * 0
      ring
    have hY : inGraphSubspace lam
        (fun i : Fin 4 => if i.val = 0 then lam 1 else if i.val = 2 then 1 else 0) := by
      show lam 1 = lam 0 * 0 + lam 1 * 1 + lam 2 * 0
      ring
    have h := hcomp _ _ hX hY
    have h' : c * (1 * 1 - 0 * 0) =
        lam 0 * (-(lam 0 * 1 - lam 1 * 0) + a * (0 * 0 - 0 * 1) - b * (0 * 1 - 0 * 0)) +
        lam 1 * ((lam 0 * 0 - lam 1 * 1) + b * (0 * 0 - 0 * 1) + a * (0 * 1 - 0 * 0)) +
        lam 2 * (0 * (1 * 1 - 0 * 0)) := h
    nlinarith [mul_self_nonneg (lam 0), mul_self_nonneg (lam 1)]
  · intro r hr hc ht
    have ha : a = 0 := by
      rw [hc] at hac
      rcases mul_eq_zero.mp hac with h | h
      · exact h
      · exact absurd (mul_self_eq_zero.mp h) hr
    subst hc; subst ht; subst ha
    refine ⟨fun X => ?_, fun p => ?_, fun X Y => ?_⟩
    · apply ext4
      · rw [fr_0, to_0, to_s]; ring
      · rw [fr_1, to_1, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · rw [fr_2, to_2, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      · rw [fr_3, to_s]
    · refine Prod.ext (ext3 _ _ ?_ ?_ ?_) ?_
      · rw [to_0, fr_0, fr_3]; ring
      · rw [to_1, fr_1, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      · rw [to_2, fr_2, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      · rw [to_s, fr_3]
    · refine Prod.ext (ext3 _ _ ?_ ?_ ?_) ?_
      · simp only [to_0, to_1, to_2, cr_0, i4_0, i4_3]; ring
      · simp only [to_0, to_1, to_2, cr_1, i4_1]; ring
      · simp only [to_0, to_1, to_2, cr_2, i4_2]; ring
      · simp only [to_s, i4_3]; ring
  · intro hc
    exact ⟨vec3 0 0 0, comp_of a b c tau 0 0 0 (by rw [hc]; ring) (by ring) (by ring)⟩
  · intro ht
    exact ⟨vec3 0 0 (c / tau), comp_of a b c tau 0 0 (c / tau) (by field_simp; ring) (by ring)
      (by ring)⟩
  · intro r hc ht
    have har : a * r = 0 := by
      rw [hc] at hac
      rcases mul_eq_zero.mp hac with h | h
      · rw [h, zero_mul]
      · have : r = 0 := mul_self_eq_zero.mp (neg_eq_zero.mp h)
        rw [this, mul_zero]
    exact ⟨vec3 r 0 (-b), comp_of a b c tau r 0 (-b) (by rw [hc, ht]; ring)
      (by linear_combination har) (by ring)⟩

end ordered

end OMA.P_mo_486709

open OMA.S_mo_486709 OMA.P_mo_486709 in
/-- All bracket identities are verified coordinatewise; independence of the cross product uses positivity of sums of squares; the Jacobi locus comes from the basis triple (e1, e2, e3); complementary subalgebras are characterised by three explicit equations; curvature is computed from the explicit Levi-Civita connection. -/
theorem OMA.solution : type_of% @OMA.S_mo_486709.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ _ _
    exact ⟨cross_lie, part1⟩
  · intro K _ _ _ a b c tau
    exact part2 a b c tau
  · intro K _ _ _ a b c tau hac
    exact part3 a b c tau hac
  · intro K _ _ _ α
    exact ⟨bv_lie α, fun X Y => ⟨curv α X Y, curv_le α X Y⟩⟩
