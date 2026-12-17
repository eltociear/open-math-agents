import OMAStatements.S_mo_282761
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_282761

open OMA.S_mo_282761 PowerSeries

section general

variable {R : Type*} [CommRing R]

theorem coeff_U (p n : ℕ) (f : PowerSeries R) :
    coeff n (UpOp p f) = coeff (p * n) f := by
  simp [UpOp]

theorem coeff_V (p n : ℕ) (f : PowerSeries R) :
    coeff n (VpOp p f) = if p ∣ n then coeff (n / p) f else 0 := by
  simp [VpOp]

theorem U_add (p : ℕ) (f g : PowerSeries R) : UpOp p (f + g) = UpOp p f + UpOp p g := by
  ext n; simp [coeff_U]

theorem U_sub (p : ℕ) (f g : PowerSeries R) : UpOp p (f - g) = UpOp p f - UpOp p g := by
  ext n; simp [coeff_U]

theorem U_Cmul (p : ℕ) (a : R) (f : PowerSeries R) :
    UpOp p (C a * f) = C a * UpOp p f := by
  ext n; simp [coeff_U, coeff_C_mul]

theorem UV (p : ℕ) (hp : 0 < p) (g : PowerSeries R) : UpOp p (VpOp p g) = g := by
  ext n
  rw [coeff_U, coeff_V, if_pos (dvd_mul_right p n), Nat.mul_div_cancel_left n hp]

def mulEmb (p : ℕ) (hp : 0 < p) : ℕ × ℕ ↪ ℕ × ℕ where
  toFun q := (p * q.1, p * q.2)
  inj' := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h.1) (Nat.eq_of_mul_eq_mul_left hp h.2)

theorem mulEmb_apply (p : ℕ) (hp : 0 < p) (q : ℕ × ℕ) : mulEmb p hp q = (p * q.1, p * q.2) := rfl

theorem U_Vmul (p : ℕ) (hp : 0 < p) (f g : PowerSeries R) :
    UpOp p (VpOp p g * f) = g * UpOp p f := by
  ext n
  rw [coeff_U, coeff_mul, coeff_mul]
  let e : ℕ × ℕ ↪ ℕ × ℕ := mulEmb p hp
  have hsub : (Finset.antidiagonal n).map e ⊆ Finset.antidiagonal (p * n) := by
    intro q hq
    simp only [Finset.mem_map, Finset.mem_antidiagonal] at hq ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    rw [mulEmb_apply, ← mul_add, hab]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ _
    simp only [e, mulEmb_apply, coeff_V, if_pos (dvd_mul_right p a),
      Nat.mul_div_cancel_left a hp, coeff_U]
  · rintro ⟨i, j⟩ hij hnot
    rw [Finset.mem_antidiagonal] at hij
    rw [coeff_V]
    split_ifs with hdi
    · exfalso
      apply hnot
      obtain ⟨a, rfl⟩ := hdi
      have hdj : p ∣ j := by
        have : j = p * n - p * a := by omega
        rw [this, ← Nat.mul_sub]
        exact dvd_mul_right _ _
      obtain ⟨b, rfl⟩ := hdj
      simp only [Finset.mem_map, Finset.mem_antidiagonal]
      refine ⟨(a, b), ?_, mulEmb_apply p hp _⟩
      have : p * (a + b) = p * n := by rw [mul_add]; exact hij
      exact Nat.eq_of_mul_eq_mul_left hp this
    · simp

theorem coeff_Xd (n : ℕ) (h : PowerSeries R) :
    coeff n (X * derivative R h) = coeff n h * (n : R) := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem U_Xd (p : ℕ) (h : PowerSeries R) :
    UpOp p (X * derivative R h) = C (p : R) * (X * derivative R (UpOp p h)) := by
  ext n
  rw [coeff_U, coeff_Xd, coeff_C_mul, coeff_Xd, coeff_U]
  push_cast
  ring

theorem map_U {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (UpOp p f) = UpOp p (PowerSeries.map φ f) := by
  ext n; simp [coeff_U, coeff_map]

theorem map_V {S : Type*} [CommRing S] (φ : R →+* S) (p : ℕ) (f : PowerSeries R) :
    PowerSeries.map φ (VpOp p f) = VpOp p (PowerSeries.map φ f) := by
  ext n
  rw [coeff_map, coeff_V, coeff_V]
  split_ifs <;> simp [coeff_map]

theorem eigen (p : ℕ) (hp : 0 < p) (c a_p : R) (f : PowerSeries R)
    (hf : UpOp p f + C c * VpOp p f = C a_p * f) :
    (UpOp p (UpOp p f) - C a_p * UpOp p f + C c * f = 0) ∧
    (UpOp p (UpOp p (VpOp p f)) - C a_p * UpOp p (VpOp p f) + C c * VpOp p f = 0) ∧
    (∀ α β : R, α + β = a_p → α * β = c →
      UpOp p (f - C β * VpOp p f) = C α * (f - C β * VpOp p f)) := by
  have h1 := congrArg (UpOp p) hf
  rw [U_add, U_Cmul, UV p hp, U_Cmul] at h1
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h1
  · rw [UV p hp]
    linear_combination hf
  · intro α β hab hc
    rw [U_sub, U_Cmul, UV p hp]
    have ha : C a_p = C α + C β := by rw [← hab, map_add]
    have hc' : C c = C α * C β := by rw [← hc, map_mul]
    rw [ha] at hf
    rw [hc'] at hf
    linear_combination hf

end general

section charp

variable (p : ℕ) [hp : Fact p.Prime]

theorem frob (g : PowerSeries (ZMod p)) : VpOp p g = g ^ p := by
  ext n
  set N := n + 1
  have hdvd : (X : PowerSeries (ZMod p)) ^ N ∣ g - (trunc N g : PowerSeries (ZMod p)) := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc, if_pos hm, sub_self]
  have hdvd2 : (X : PowerSeries (ZMod p)) ^ N ∣
      g ^ p - ((trunc N g : PowerSeries (ZMod p))) ^ p :=
    hdvd.trans (sub_dvd_pow_sub_pow _ _ _)
  rw [X_pow_dvd_iff] at hdvd2
  have := hdvd2 n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← ZMod.expand_card,
    Polynomial.coeff_expand hp.out.pos, coeff_V]
  split_ifs with h
  · rw [coeff_trunc, if_pos]
    exact lt_of_le_of_lt (Nat.div_le_self n p) (Nat.lt_succ_self n)
  · rfl

theorem Xd_zero (h : PowerSeries (ZMod p)) :
    UpOp p (X * derivative (ZMod p) h) = 0 := by
  rw [U_Xd, ZMod.natCast_self, map_zero, zero_mul]

theorem decomp (f : PowerSeries (ZMod p)) : ∃ h : PowerSeries (ZMod p),
    f = (UpOp p f) ^ p + X * derivative (ZMod p) h := by
  refine ⟨PowerSeries.mk fun n => if p ∣ n then 0 else coeff n f * ((n : ZMod p))⁻¹, ?_⟩
  ext n
  rw [← frob, map_add, coeff_V, coeff_Xd, coeff_mk]
  by_cases h : p ∣ n
  · rw [if_pos h, if_pos h, coeff_U, Nat.mul_div_cancel' h, zero_mul, add_zero]
  · rw [if_neg h, if_neg h, zero_add]
    have hn : (n : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]

theorem heckeMod (k : ℕ) (hk : 2 ≤ k) (f : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom (ZMod p)) (HeckeTp p k f) =
      UpOp p (PowerSeries.map (Int.castRingHom (ZMod p)) f) := by
  have hk1 : (p : ZMod p) ^ (k - 1) = 0 := by
    rw [ZMod.natCast_self]
    exact zero_pow (by omega)
  have hpz : (p : (ZMod p)⟦X⟧) = 0 := by
    rw [← map_natCast (C : ZMod p →+* (ZMod p)⟦X⟧) p, ZMod.natCast_self, map_zero]
  simp only [HeckeTp, map_add, map_mul, map_U, map_V, map_pow, map_natCast]
  rw [hpz, zero_pow (by omega), zero_mul, add_zero]

end charp

end OMA.P_mo_282761

open OMA.P_mo_282761 PowerSeries in
/-- Coefficientwise: U_p(V_p g · f) = g · U_p f and U_p(q h') = p q (U_p h)'; in char p Frobenius
equals V_p (via truncation and expand_card), giving Cartier decomposition; the Hecke facts are
linear combinations of the eigen-equation after applying U_p (U_p V_p = id). -/
theorem OMA.solution : type_of% @OMA.S_mo_282761.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp0 : 0 < p := hp.out.pos
    refine ⟨frob p, ?_, Xd_zero p, decomp p, ?_⟩
    · intro f g
      rw [← frob, U_Vmul p hp0]
    · intro Ψ hadd hpow hX f
      obtain ⟨h, hh⟩ := decomp p f
      conv_lhs => rw [hh]
      rw [hadd, hpow, hX, add_zero]
  · intro p hp
    have hp0 : 0 < p := hp.out.pos
    refine ⟨fun f => map_U _ p f, fun R _ f g => ⟨U_Vmul p hp0 f g, UV p hp0 g⟩,
      fun R _ h => U_Xd p h, ⟨?_, ?_⟩⟩
    · exact heckeMod p 2 le_rfl
    · intro h
      have hpp : p * p ≠ 1 := fun h1 => hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
      have := congrArg (coeff p) h
      rw [OMA.S_mo_282761.HeckeTp, map_add, coeff_U, coeff_C_mul, coeff_V, if_pos (dvd_refl p),
        Nat.div_self hp0] at this
      simp [coeff_X, hpp] at this
      exact hp.out.ne_zero this
  · intro p hp k hk
    have hp0 : 0 < p := hp.out.pos
    have hmod := heckeMod p k hk
    refine ⟨hmod, ?_, ?_⟩
    · intro R _ a_p f hf
      exact eigen p hp0 _ a_p f hf
    · intro a_p f hf
      rw [← hmod, hf, map_mul, map_C]
      rfl
