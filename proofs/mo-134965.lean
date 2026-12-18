import OMAStatements.S_mo_134965
import Mathlib

namespace OMA.P_mo_134965
open OMA.S_mo_134965

def grp (H : SimpleGroup) : Group H.Carrier where
  mul := H.mul
  one := H.one
  inv := H.inv
  mul_assoc := H.mul_assoc
  one_mul := H.one_mul
  mul_one := H.mul_one
  inv_mul_cancel := H.inv_mul

theorem mk_eq (a b c d : Int) :
    mkSym2 a b = mkSym2 c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkSym2
  split_ifs <;> simp only [Sym2Int.mk.injEq] <;> omega

theorem even_conj (x y : EvenGRed) : gredConj x.1 y.1 ↔ evenPairInv x = evenPairInv y := by
  rcases x with ⟨⟨a, b, p⟩, hp⟩
  rcases y with ⟨⟨a', b', p'⟩, hp'⟩
  simp only at hp hp'
  subst hp hp'
  simp only [evenPairInv, mk_eq, gredConj]
  constructor
  · rintro ⟨⟨c, d, q⟩, h⟩
    cases q <;> simp [gredMul, gredInv] at h <;> omega
  · rintro (h | h)
    · exact ⟨⟨0, 0, false⟩, by simp [gredMul, gredInv]; omega⟩
    · exact ⟨⟨0, 0, true⟩, by simp [gredMul, gredInv]; omega⟩

theorem odd_conj (x y : OddGRed) : gredConj x.1 y.1 ↔ oddSumInv x = oddSumInv y := by
  rcases x with ⟨⟨a, b, p⟩, hp⟩
  rcases y with ⟨⟨a', b', p'⟩, hp'⟩
  simp only at hp hp'
  subst hp hp'
  simp only [oddSumInv, gredConj]
  constructor
  · rintro ⟨⟨c, d, q⟩, h⟩
    cases q <;> simp [gredMul, gredInv] at h <;> omega
  · intro h
    exact ⟨⟨a' - a, 0, false⟩, by simp [gredMul, gredInv]; omega⟩

theorem univ (H : SimpleGroup) (xH tH : H.Carrier)
    (h1 : H.mul tH tH = H.one)
    (h2 : H.mul xH (H.mul (H.mul tH xH) tH) = H.mul (H.mul (H.mul tH xH) tH) xH) :
    ∃ φ : GRedHom H,
      φ.toFun gredMeridian = xH ∧ φ.toFun gredRP1 = tH ∧
      ∀ ψ : GRedHom H,
        ψ.toFun gredMeridian = xH → ψ.toFun gredRP1 = tH →
        ∀ g, ψ.toFun g = φ.toFun g := by
  let _ := grp H
  set x := xH
  set t := tH
  have ht : t * t = 1 := h1
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  set y := t * x * t with hy
  have hc : Commute x y := h2
  have s1 : ∀ n : ℤ, t * x ^ n = y ^ n * t := by
    intro n
    have : SemiconjBy t x y := by
      show t * x = t * x * t * t
      rw [mul_assoc (t * x), ht, mul_one]
    exact (this.zpow_right n).eq
  have s2 : ∀ n : ℤ, t * y ^ n = x ^ n * t := by
    intro n
    have : SemiconjBy t y x := by
      show t * (t * x * t) = x * t
      rw [← mul_assoc, ← mul_assoc, ht, one_mul]
    exact (this.zpow_right n).eq
  let T : Bool → H.Carrier := fun p => if p then t else 1
  let F : GRedElem → H.Carrier := fun g => x ^ g.a * (y ^ g.b * T g.parity)
  have L1 : ∀ (a b c d : ℤ) (S : H.Carrier),
      x ^ a * (y ^ b * (x ^ c * (y ^ d * S))) = x ^ (a + c) * (y ^ (b + d) * S) := by
    intro a b c d S
    rw [zpow_add, zpow_add, ← (hc.zpow_zpow c b).left_comm]
    simp only [mul_assoc]
  have L2 : ∀ (a b c d : ℤ) (S : H.Carrier),
      x ^ a * (y ^ b * (y ^ c * (x ^ d * S))) = x ^ (a + d) * (y ^ (b + c) * S) := by
    intro a b c d S
    rw [← mul_assoc (y ^ c), ← (hc.zpow_zpow d c).eq, mul_assoc, L1]
  have hT : ∀ p, t * T p = T (!p) := by
    intro p; cases p <;> simp [T, ht]
  have Fmul : ∀ g₁ g₂, F (gredMul g₁ g₂) = F g₁ * F g₂ := by
    rintro ⟨a1, b1, p1⟩ ⟨a2, b2, p2⟩
    cases p1
    · simp only [F, gredMul, T, Bool.false_eq_true, if_false, mul_one, mul_assoc]
      rw [L1]
    · simp only [F, gredMul, if_true]
      simp only [mul_assoc]
      rw [show T true = t from rfl, ← mul_assoc t (x ^ a2), s1, mul_assoc, ← mul_assoc t (y ^ b2), s2, mul_assoc, hT, L2]
  have F1 : F gredOne = 1 := by simp [F, gredOne, T]
  refine ⟨⟨F, F1, Fmul⟩, ?_, ?_, ?_⟩
  · simp [F, gredMeridian, T]
  · simp [F, gredRP1, T]
  · intro ψ hx ht'
    have hm : ∀ g₁ g₂, ψ.toFun (gredMul g₁ g₂) = ψ.toFun g₁ * ψ.toFun g₂ := ψ.map_mul
    have h1' : ψ.toFun gredOne = 1 := ψ.map_one
    have hX : ∀ n : ℤ, ψ.toFun ⟨n, 0, false⟩ = x ^ n := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa [gredOne] using h1'
      | succ i ih =>
        have e : (⟨(i : ℤ) + 1, 0, false⟩ : GRedElem) = gredMul ⟨i, 0, false⟩ gredMeridian := by
          simp [gredMul, gredMeridian]
        rw [e, hm, ih, hx, zpow_add_one]
      | pred i ih =>
        have e : (⟨-(i : ℤ), 0, false⟩ : GRedElem) = gredMul ⟨-(i : ℤ) - 1, 0, false⟩ gredMeridian := by
          simp [gredMul, gredMeridian]
        rw [e, hm, hx] at ih
        rw [zpow_sub_one, ← ih, mul_inv_cancel_right]
    have hY : ∀ n : ℤ, ψ.toFun ⟨0, n, false⟩ = y ^ n := by
      intro n
      have e : (⟨0, n, false⟩ : GRedElem) = gredMul gredRP1 (gredMul ⟨n, 0, false⟩ gredRP1) := by
        simp [gredMul, gredRP1]
      rw [e, hm, hm, hX, ht', hy]
      have := conj_zpow (i := n) (a := t) (b := x)
      rw [htinv] at this
      rw [this, mul_assoc]
    have hP : ∀ p : Bool, ψ.toFun ⟨0, 0, p⟩ = T p := by
      intro p
      cases p
      · simpa [gredOne, T] using h1'
      · simpa [gredRP1, T] using ht'
    intro g
    rcases g with ⟨a, b, p⟩
    have e : (⟨a, b, p⟩ : GRedElem) = gredMul ⟨a, 0, false⟩ (gredMul ⟨0, b, false⟩ ⟨0, 0, p⟩) := by
      simp [gredMul]
    rw [e, hm, hm, hX, hY, hP]
    show _ = F (gredMul ⟨a, 0, false⟩ (gredMul ⟨0, b, false⟩ ⟨0, 0, p⟩))
    rw [← e]

end OMA.P_mo_134965

open OMA.S_mo_134965 OMA.P_mo_134965 in
/-- G_red is an explicit Z²⋊Z/2 group; conjugacy classes computed by hand; universal property via
the normal form x^a (txt)^b t^ε; the link-class facts are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_134965.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨a1, b1, p1⟩ ⟨a2, b2, p2⟩ ⟨a3, b3, p3⟩
    cases p1 <;> cases p2 <;> cases p3 <;> simp [gredMul] <;> omega
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredOne]
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredOne, gredInv]
  · simp [gredMul, gredRP1, gredOne]
  · rintro ⟨a, b, p⟩
    cases p <;> simp [gredMul, gredMeridian, gredInv] <;> omega
  · exact univ
  · exact even_conj
  · refine ⟨Quot.lift evenPairInv (fun x y h => (even_conj x y).1 h), ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro u v
      induction u using Quot.ind
      induction v using Quot.ind
      intro h
      exact Quot.sound ((even_conj _ _).2 h)
    · rintro ⟨lo, hi, hle⟩
      refine ⟨Quot.mk _ ⟨⟨lo, hi, false⟩, rfl⟩, ?_⟩
      show mkSym2 lo hi = _
      unfold mkSym2
      rw [dif_pos hle]
  · exact odd_conj
  · refine ⟨Quot.lift oddSumInv (fun x y h => (odd_conj x y).1 h), ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro u v
      induction u using Quot.ind
      induction v using Quot.ind
      intro h
      exact Quot.sound ((odd_conj _ _).2 h)
    · intro m
      refine ⟨Quot.mk _ ⟨⟨m, 0, true⟩, rfl⟩, ?_⟩
      show m + 0 = m
      omega
  · intro k; simp [totalLinking]
  · intro m hm
    exact ⟨(m - 1) / 2, by simp [totalLinking]; omega⟩
  · intro c
    cases c with
    | type00 p =>
      rcases p with ⟨lo, hi, h⟩
      simp [reverseOrientation, totalLinking]
    | type10 n => simp [reverseOrientation, totalLinking]
    | type01 n => simp [reverseOrientation, totalLinking]
    | type11 k => simp [reverseOrientation, totalLinking]; omega
  · refine ⟨⟨⟨0, 2, false⟩, rfl⟩, ⟨⟨1, 1, false⟩, rfl⟩, by decide, ?_⟩
    intro h
    have := (even_conj _ _).1 h
    simp only [evenPairInv, mk_eq] at this
    omega
  · intro a _
    simp [reverseOrientation]
  · intro k
    simp [reverseOrientation]
    omega
