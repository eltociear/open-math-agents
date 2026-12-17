import OMAStatements.S_mo_173556
import Mathlib.Tactic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace OMA.P_mo_173556
open OMA.S_mo_173556

section
variable {E F : Type} [Field E] [Field F]

open Classical in
noncomputable def cx (χ : MultChar E F) (x : E) : F := if h : x = 0 then 0 else χ.toFun ⟨x, h⟩

theorem cx_val (χ : MultChar E F) (u : { z : E // z ≠ 0 }) : χ.toFun u = cx χ u.1 := by
  unfold cx; rw [dif_neg u.2]

theorem cx_mul (χ : MultChar E F) {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    cx χ (x * y) = cx χ x * cx χ y := by
  unfold cx; rw [dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy]
  exact χ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

theorem cx_one (χ : MultChar E F) : cx χ 1 = 1 := by
  unfold cx; rw [dif_neg one_ne_zero]; exact χ.map_one

theorem cx_ne (χ : MultChar E F) {x : E} (hx : x ≠ 0) : cx χ x ≠ 0 := by
  unfold cx; rw [dif_neg hx]; exact χ.ne_zero _

theorem cz (σ : FieldInvolution E) : σ.conj 0 = 0 := by
  have hadd := σ.map_add 0 0
  rw [add_zero] at hadd
  exact add_left_cancel (hadd.symm.trans (add_zero _).symm)

theorem cneg (σ : FieldInvolution E) (x : E) : σ.conj (-x) = -σ.conj x := by
  have h := σ.map_add x (-x)
  rw [add_neg_cancel, cz] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem cne (σ : FieldInvolution E) {x : E} (hx : x ≠ 0) : σ.conj x ≠ 0 := by
  intro h; apply hx
  have := congrArg σ.conj h
  rwa [σ.invol, cz] at this

theorem assoc (σ : FieldInvolution E) (g h k : WeilR E) :
    weilMul σ (weilMul σ g h) k = weilMul σ g (weilMul σ h k) := by
  obtain ⟨b1, z1⟩ := g
  obtain ⟨b2, z2⟩ := h
  obtain ⟨b3, z3⟩ := k
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [weilMul, Prod.mk.injEq, Subtype.mk.injEq, true_and, σ.map_mul, cneg, σ.invol] <;>
    ring

theorem hom (σ : FieldInvolution E) (χ : MultChar E F) (g h : WeilR E) :
    indWeilParam σ χ (weilMul σ g h) = mat2Mul (indWeilParam σ χ g) (indWeilParam σ χ h) := by
  obtain ⟨b1, ⟨z1, h1⟩⟩ := g
  obtain ⟨b2, ⟨z2, h2⟩⟩ := h
  have h1' := cne σ h1
  have h2' := cne σ h2
  have hm : (-1 : E) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  cases b1 <;> cases b2 <;>
    simp only [weilMul, indWeilParam, mat2Mul, conjUnit, cx_val, Mat2.mk.injEq, σ.map_mul,
      σ.invol, cneg]
  · simp only [cx_mul χ h1 h2, cx_mul χ h1' h2']
    refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [cx_mul χ h1' h2, cx_mul χ h1 h2']
    refine ⟨by ring, by ring, by ring, by ring⟩
  · simp only [cx_mul χ h1 h2, cx_mul χ h1' h2']
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rw [neg_eq_neg_one_mul (σ.conj z1 * z2), neg_eq_neg_one_mul (z1 * σ.conj z2),
      cx_mul χ hm (mul_ne_zero h1' h2), cx_mul χ hm (mul_ne_zero h1 h2'),
      cx_mul χ h1' h2, cx_mul χ h1 h2']
    refine ⟨by ring, by ring, by ring, by ring⟩

end

def toG (u : Int × Int) : GaussianInt := ⟨u.1, u.2⟩

theorem toG_mul (u v : Int × Int) : toG (gaussMul u v) = toG u * toG v := by
  apply Zsqrtd.ext <;> simp [toG, gaussMul] <;> ring

theorem toG_pow (u : Int × Int) (n : Nat) : toG (gaussPow u n) = toG u ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gaussPow, toG_mul, ih, pow_succ, mul_comm]

noncomputable def psi : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide⟩

theorem part4 (p q : Nat) :
    (∀ z : ℤ × ℤ, z ≠ (0, 0) →
        gaussMul (gaussPow z p) (gaussPow (gaussConj z) q) =
        gaussMul (gaussPow z q) (gaussPow (gaussConj z) p)) ↔ p = q := by
  constructor
  · intro h
    have key : ∀ a b : Nat, a < b →
        toG (3, 4) ^ a * toG (3, -4) ^ b ≠ toG (3, 4) ^ b * toG (3, -4) ^ a := by
      intro a b hab heq
      obtain ⟨m, rfl⟩ : ∃ m, b = a + (m + 1) := ⟨b - a - 1, by omega⟩
      have hw : toG (3, 4) ≠ 0 := by
        intro h0; have := congrArg Zsqrtd.re h0; simp [toG] at this
      have hw' : toG (3, -4) ≠ 0 := by
        intro h0; have := congrArg Zsqrtd.re h0; simp [toG] at this
      have hc : toG (3, 4) ^ a * toG (3, -4) ^ a ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hw) (pow_ne_zero _ hw')
      have e : toG (3, -4) ^ (m + 1) = toG (3, 4) ^ (m + 1) := by
        apply mul_left_cancel₀ hc
        rw [pow_add, pow_add] at heq
        linear_combination heq
      have := congrArg psi e
      rw [map_pow, map_pow] at this
      have v1 : psi (toG (3, 4)) = 1 := by
        simp only [psi, toG, Zsqrtd.lift_apply_apply]; decide
      have v2 : psi (toG (3, -4)) = 0 := by
        simp only [psi, toG, Zsqrtd.lift_apply_apply]; decide
      rw [v1, v2, one_pow, zero_pow (Nat.succ_ne_zero m)] at this
      exact absurd this (by decide)
    have h34 := congrArg toG (h (3, 4) (by decide))
    simp only [toG_mul, toG_pow, gaussConj] at h34
    rcases lt_trichotomy p q with hpq | hpq | hpq
    · exact absurd h34 (key p q hpq)
    · exact hpq
    · exact absurd h34.symm (key q p hpq)
  · rintro rfl _ _; rfl

end OMA.P_mo_173556

/-- Associativity and the homomorphism property are case checks using that `conj` is a ring
automorphism and `χ` is multiplicative; irreducibility compares the actions of `z` and `j` on a
putative line; `(s, 1)` spans an invariant line in the self-conjugate case; for part 4, cancel in
`ℤ[i]` and map `i ↦ 2` into `ZMod 5`, where `3 + 4i ↦ 1` and `3 - 4i ↦ 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_173556.main := by
  open OMA.S_mo_173556 OMA.P_mo_173556 in
  refine ⟨fun E F _ _ σ χ => ⟨assoc σ, ?_, hom σ χ⟩, fun E F _ _ σ χ => ⟨?_, ?_⟩,
    fun E F _ _ σ χ => ⟨?_, ?_, ?_⟩, part4⟩
  · simp only [indWeilParam, conjUnit, cx_val, σ.map_one, cx_one]
  · rintro ⟨⟨z, hz⟩, hne⟩ ⟨v1, v2⟩ hv hall
    have hm : (-1 : E) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have e1 := hall (false, ⟨z, hz⟩)
    have e2 := hall (true, ⟨1, one_ne_zero⟩)
    simp only [indWeilParam, mat2Apply, conjUnit, cx_val, σ.map_one, cx_one] at e1 e2 hne
    have hc := cx_ne χ hm
    have h12 : v1 * v2 * (cx χ (σ.conj z) - cx χ z) = 0 := by linear_combination e1
    have hd : cx χ (σ.conj z) - cx χ z ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    rcases mul_eq_zero.1 ((mul_eq_zero.1 h12).resolve_right hd) with h0 | h0
    · subst h0
      have : cx χ (-1) * (v2 * v2) = 0 := by linear_combination -e2
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hc h3
      · exact hv (by rw [mul_self_eq_zero.1 h3])
    · subst h0
      have : v1 * v1 = 0 := by linear_combination e2
      exact hv (by rw [mul_self_eq_zero.1 this])
  · rintro hcon ⟨s, hs⟩ hirr
    apply hirr (s, 1) (by simp)
    rintro ⟨b, ⟨z, hz⟩⟩
    have := hcon ⟨z, hz⟩
    simp only [conjUnit, cx_val] at this hs
    cases b <;> simp only [indWeilParam, mat2Apply, conjUnit, cx_val]
    · rw [this]; ring
    · rw [← this, ← hs]; ring
  · intro z
    simp [indWeilParam, mat2Apply]
  · rintro ⟨z, hz⟩
    simp only [indWeilParam, mat2Mul, conjUnit, cx_val, σ.invol, σ.map_one, Mat2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · rintro ⟨b, z⟩
    cases b <;> simp only [indWeilParam, mat2Mul, mat2Scale, weilSgn, Mat2.mk.injEq] <;>
      simp <;> ring_nf <;> simp
