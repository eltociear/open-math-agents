import OMAReductions.R_oeis_a399358_R1
import Mathlib

/-!
# `oeis-a399358.R1.H2`

For `a = 84 t + 7` and `p = a² - a + 1 = 7056 t² + 1092 t + 43` prime (so `p = 6 f + 1`), we show
`C(3f, 2f) * 7 ^ f ≡ 2 a - 1 (mod p)`.

Sketch (classical Jacobi-sum evaluation, done by hand with point counts):
* `c = a - 1` is a primitive cube root of unity in `ZMod p`; let `n₀, n₁, n₂` be the numbers of
  `x` with `(x (1 - x)) ^ (2f) = 1, c, c²`.  For any ring `R` with `w² + w + 1 = 0` the cubic
  character `χ_w(x) = τ(x ^ (2f))` has Jacobi sum `J(χ_w, χ_w) = n₀ + n₁ w + n₂ w²`.
* In `ZMod p` (power sums): `n₀ + n₁ c + n₂ c² = 0` and
  `n₀ + n₁ c² + n₂ c = -C(4f, 2f) = -C(3f, 2f) 4 ^ (2f)`.
* In `ℂ`: `|J|² = p`, so `A² - A B + B² = p` for `A = n₀ - n₂`, `B = n₁ - n₂`; with
  `p ∣ A + B (a - 1)` this leaves six candidates, and orbit counting (`x ↦ 1/(1-x)`, mod 3) plus
  `n₀ + n₁ + n₂ = p - 2` pins down `(A, B) = (-a, 1 - a)`.
* The involution `x ↦ 1 - x` (mod 2) then gives `4 ^ (2f) = 1`, hence `C(3f, 2f) = a + 1`.
* In a characteristic-7 field with a primitive `p`-th root of unity, `J = 2`, `g³ = p J = 2` and
  Frobenius `g⁷ = χ(7)⁻¹ g` give `χ(7) = 2`, i.e. `7 ^ (2f) = c`; quadratic reciprocity gives
  `7 ^ (3f) = -1`; so `7 ^ f = a` and `C(3f, 2f) 7 ^ f = a (a + 1) = 2 a - 1`.
-/

namespace OMA.A399358H2
open Finset

/-- Cubic data: `c` is a primitive cube root of unity in `ZMod p`, and `3 * m = p - 1`. -/
structure Data (p : ℕ) (c : ZMod p) (m : ℕ) : Prop where
  hc : c ^ 2 + c + 1 = 0
  h3 : (3 : ZMod p) ≠ 0
  h2 : (2 : ZMod p) ≠ 0
  hm : 3 * m + 1 = p
  hmE : Even m

section general
variable {p : ℕ} [hp : Fact p.Prime] {c : ZMod p} {m : ℕ}

lemma Data.c_cube (D : Data p c m) : c ^ 3 = 1 := by linear_combination (c - 1) * D.hc
lemma Data.c_ne_one (D : Data p c m) : c ≠ 1 := by
  intro h; apply D.h3; have := D.hc; rw [h] at this; linear_combination this
lemma Data.c_ne_zero (D : Data p c m) : c ≠ 0 := by
  intro h; have := D.hc; rw [h] at this; simp at this
lemma Data.csq_ne_one (D : Data p c m) : c ^ 2 ≠ 1 := by
  intro h; apply D.h3; linear_combination (c - 1) * h + (2 - c) * D.hc
lemma Data.csq_ne_c (D : Data p c m) : c ^ 2 ≠ c := by
  intro h
  have : c * (c - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h | h
  · exact D.c_ne_zero h
  · exact D.c_ne_one (sub_eq_zero.mp h)
lemma Data.csq_ne_zero (D : Data p c m) : c ^ 2 ≠ 0 := pow_ne_zero _ D.c_ne_zero
lemma Data.m_pos (D : Data p c m) : m ≠ 0 := by
  rintro rfl; have := D.hm; have := hp.out.two_le; omega

lemma Data.pow_mem (D : Data p c m) (x : ZMod p) :
    x ^ m = 0 ∨ x ^ m = 1 ∨ x ^ m = c ∨ x ^ m = c ^ 2 := by
  by_cases hx : x = 0
  · left; rw [hx, zero_pow D.m_pos]
  · right
    have h1 : (x ^ m) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm, show 3 * m = p - 1 from by have := D.hm; omega]
      exact ZMod.pow_card_sub_one_eq_one hx
    have h2 : (x ^ m - 1) * ((x ^ m - c) * (x ^ m - c ^ 2)) = 0 := by
      linear_combination h1 + (x ^ m - 1) * (- x ^ m + c - 1) * D.hc
    rcases mul_eq_zero.mp h2 with h | h
    · left; exact sub_eq_zero.mp h
    · rcases mul_eq_zero.mp h with h | h
      · right; left; exact sub_eq_zero.mp h
      · right; right; exact sub_eq_zero.mp h

lemma Data.pow_mem' (D : Data p c m) {x : ZMod p} (hx : x ≠ 0) :
    x ^ m = 1 ∨ x ^ m = c ∨ x ^ m = c ^ 2 := by
  rcases D.pow_mem x with h | h
  · exact absurd (eq_zero_of_pow_eq_zero h) hx
  · exact h

/-- The transfer of cube roots of unity `1, c, c²` of `ZMod p` to `1, w, w²` in `R`. -/
def tau {R : Type*} [CommRing R] (c : ZMod p) (w : R) (y : ZMod p) : R :=
  if y = 1 then 1 else if y = c then w else if y = c ^ 2 then w ^ 2 else 0

section tau
variable {R : Type*} [CommRing R] (w : R)

lemma tau_one : tau c w 1 = 1 := by simp [tau]
lemma tau_c (D : Data p c m) : tau c w c = w := by simp [tau, D.c_ne_one]
lemma tau_csq (D : Data p c m) : tau c w (c ^ 2) = w ^ 2 := by
  simp [tau, D.csq_ne_one, D.csq_ne_c]
lemma tau_zero (D : Data p c m) : tau c w 0 = 0 := by
  simp [tau, D.c_ne_zero.symm, D.csq_ne_zero.symm]

lemma tau_mul (D : Data p c m) {w : R} (hw : w ^ 2 + w + 1 = 0) {y z : ZMod p}
    (hy : y = 0 ∨ y = 1 ∨ y = c ∨ y = c ^ 2) (hz : z = 0 ∨ z = 1 ∨ z = c ∨ z = c ^ 2) :
    tau c w (y * z) = tau c w y * tau c w z := by
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  have c3 := D.c_cube
  have e1 : c * c = c ^ 2 := by ring
  have e2 : c * c ^ 2 = 1 := by linear_combination c3
  have e3 : c ^ 2 * c = 1 := by linear_combination c3
  have e4 : c ^ 2 * c ^ 2 = c := by linear_combination c * c3
  have f1 : w * w = w ^ 2 := by ring
  have f2 : w * w ^ 2 = 1 := by linear_combination hw3
  have f3 : w ^ 2 * w = 1 := by linear_combination hw3
  have f4 : w ^ 2 * w ^ 2 = w := by linear_combination w * hw3
  rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [zero_mul, mul_zero, one_mul, mul_one, e1, e2, e3, e4, tau_zero w D, tau_one,
      tau_c w D, tau_csq w D, f1, f2, f3, f4]

end tau

/-- The cubic multiplicative character `x ↦ τ(x ^ m)` with values in `R`. -/
def mkChar {R : Type*} [CommRing R] (D : Data p c m) (w : R) (hw : w ^ 2 + w + 1 = 0) :
    MulChar (ZMod p) R :=
  { toFun := fun x => tau c w (x ^ m)
    map_one' := by simp [tau]
    map_mul' := fun x y => by
      rw [mul_pow]; exact tau_mul D hw (D.pow_mem x) (D.pow_mem y)
    map_nonunit' := fun x hx => by
      have hx0 : x = 0 := by
        by_contra h; exact hx (isUnit_iff_ne_zero.mpr h)
      subst hx0
      show tau c w (0 ^ m) = 0
      rw [zero_pow D.m_pos]; exact tau_zero w D }

lemma mkChar_apply {R : Type*} [CommRing R] (D : Data p c m) (w : R) (hw : w ^ 2 + w + 1 = 0)
    (x : ZMod p) : mkChar D w hw x = tau c w (x ^ m) := rfl

/-- Number of `x` with `(x(1-x))^m = y`. -/
def cnt (p m : ℕ) [NeZero p] (y : ZMod p) : ℕ := (univ.filter fun x : ZMod p => (x * (1 - x)) ^ m = y).card

lemma sum_tau {R : Type*} [CommRing R] (D : Data p c m) (w : R) :
    ∑ x : ZMod p, tau c w ((x * (1 - x)) ^ m)
      = (cnt p m 1 : R) + cnt p m c * w + cnt p m (c ^ 2) * w ^ 2 := by
  have key : ∀ y : ZMod p, tau c w y = (if y = 1 then (1 : R) else 0) + (if y = c then w else 0)
      + (if y = c ^ 2 then w ^ 2 else 0) := by
    intro y
    by_cases h1 : y = 1
    · subst h1; simp [tau, D.c_ne_one.symm, D.csq_ne_one.symm]
    · by_cases h2 : y = c
      · subst h2; simp [tau, D.c_ne_one, D.csq_ne_c.symm]
      · by_cases h3 : y = c ^ 2
        · subst h3; simp [tau, D.csq_ne_one, D.csq_ne_c]
        · simp [tau, h1, h2, h3]
  simp_rw [key, sum_add_distrib]
  simp [cnt, Finset.sum_ite]

lemma jacobi_mkChar {R : Type*} [CommRing R] (D : Data p c m) (w : R) (hw : w ^ 2 + w + 1 = 0) :
    jacobiSum (mkChar D w hw) (mkChar D w hw)
      = (cnt p m 1 : R) + cnt p m c * w + cnt p m (c ^ 2) * w ^ 2 := by
  rw [← sum_tau D w, jacobiSum]
  refine sum_congr rfl fun x _ => ?_
  rw [← map_mul, mkChar_apply]

lemma sumF1 (D : Data p c m) :
    ∑ x : ZMod p, (x * (1 - x)) ^ m
      = (cnt p m 1 : ZMod p) + cnt p m c * c + cnt p m (c ^ 2) * c ^ 2 := by
  rw [← sum_tau D c]
  refine sum_congr rfl fun x _ => ?_
  rcases D.pow_mem (x * (1 - x)) with h | h | h | h <;> rw [h]
  · rw [tau_zero c D]
  · rw [tau_one]
  · rw [tau_c c D]
  · rw [tau_csq c D]

lemma sumF2 (D : Data p c m) :
    ∑ x : ZMod p, (x * (1 - x)) ^ (2 * m)
      = (cnt p m 1 : ZMod p) + cnt p m c * c ^ 2 + cnt p m (c ^ 2) * (c ^ 2) ^ 2 := by
  rw [← sum_tau D (c ^ 2)]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm 2 m, pow_mul]
  rcases D.pow_mem (x * (1 - x)) with h | h | h | h <;> rw [h]
  · rw [tau_zero _ D]; ring
  · rw [tau_one]; ring
  · rw [tau_c _ D]
  · rw [tau_csq _ D]

lemma sum_pow_all (i : ℕ) (hi : i ≠ 0) :
    ∑ x : ZMod p, x ^ i = if (p - 1) ∣ i then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  have h := FiniteField.sum_pow_units (ZMod p) i
  rw [ZMod.card] at h
  calc ∑ x : ZMod p, x ^ i = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ i := by
        rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow hi, add_zero]
    _ = ∑ x : (ZMod p)ˣ, (x ^ i : ZMod p) := by simp [φ, ← this, univ.sum_map φ]
    _ = _ := h

lemma sum_expand (n : ℕ) : ∑ x : ZMod p, (x * (1 - x)) ^ n
    = ∑ k ∈ range (n + 1), ((n.choose k : ZMod p) * (-1) ^ k) * ∑ x : ZMod p, x ^ (n + k) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_pow, sub_eq_neg_add, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [one_pow, pow_add, neg_pow]; ring

lemma sum_m (D : Data p c m) : ∑ x : ZMod p, (x * (1 - x)) ^ m = 0 := by
  rw [sum_expand]
  refine sum_eq_zero fun k hk => ?_
  have hk' := mem_range.mp hk
  have hm := D.hm
  have hm0 := D.m_pos
  rw [sum_pow_all _ (by omega), if_neg, mul_zero]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

lemma sum_2m (D : Data p c m) :
    ∑ x : ZMod p, (x * (1 - x)) ^ (2 * m) = -(((2 * m).choose m : ℕ) : ZMod p) := by
  have hm := D.hm
  have hm0 := D.m_pos
  rw [sum_expand, sum_eq_single m]
  · rw [sum_pow_all _ (by omega), if_pos ⟨1, by omega⟩, D.hmE.neg_one_pow]; ring
  · intro k hk hkm
    have hk' := mem_range.mp hk
    rw [sum_pow_all _ (by omega), if_neg, mul_zero]
    rintro ⟨d, hd⟩
    have hp1 : p - 1 = 3 * m := by omega
    rw [hp1] at hd
    rcases d with _ | _ | d
    · omega
    · omega
    · have : 3 * m * (d + 1 + 1) = 3 * m * d + 6 * m := by ring
      have : 0 ≤ 3 * m * d := Nat.zero_le _
      omega
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma choose_half (N : ℕ) (hN : 2 * N + 1 = p) : ∀ k, k < p →
    ((N.choose k : ℕ) : ZMod p) * 4 ^ k = (-1) ^ k * (Nat.centralBinom k : ZMod p) := by
  have hN' : (2 : ZMod p) * N + 1 = 0 := by
    have : ((2 * N + 1 : ℕ) : ZMod p) = 0 := by rw [hN]; exact ZMod.natCast_self p
    push_cast at this; exact this
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
      omega
    have h1 : ((N.choose (k + 1) : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)
        = (N.choose k : ZMod p) * ((N : ZMod p) - k) := by
      by_cases hkN : k ≤ N
      · have := Nat.choose_succ_right_eq N k
        have h' := congrArg (Nat.cast : ℕ → ZMod p) this
        push_cast [Nat.cast_sub hkN] at h'
        push_cast
        exact h'
      · rw [Nat.choose_eq_zero_of_lt (by omega : N < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : N < k)]
        simp
    have h2 : ((k + 1 : ℕ) : ZMod p) * (Nat.centralBinom (k + 1) : ZMod p)
        = 2 * (2 * (k : ZMod p) + 1) * (Nat.centralBinom k : ZMod p) := by
      have := Nat.succ_mul_centralBinom_succ k
      have h' := congrArg (Nat.cast : ℕ → ZMod p) this
      push_cast at h'
      push_cast
      exact h'
    apply mul_right_cancel₀ hk0
    push_cast at h1 h2 ⊢
    linear_combination (4 : ZMod p) ^ (k + 1) * h1 + 4 * ((N : ZMod p) - k) * ih'
      + 2 * (-1) ^ k * (Nat.centralBinom k : ZMod p) * hN' + (-1) ^ k * h2

lemma choose_eq (D : Data p c m) (N : ℕ) (hN : 2 * N + 1 = p) :
    ((N.choose m : ℕ) : ZMod p) * 4 ^ m = ((2 * m).choose m : ℕ) := by
  have hm := D.hm
  rw [choose_half N hN m (by omega), D.hmE.neg_one_pow, one_mul, Nat.centralBinom_eq_two_mul_choose]

omit hp in
lemma dvd_card_of_fpf {α : Type*} [DecidableEq α] (S : Finset α) (s : α → α) (q : ℕ)
    [hq : Fact q.Prime] (hmap : ∀ x ∈ S, s x ∈ S) (hiter : ∀ x ∈ S, s^[q] x = x)
    (hfp : ∀ x ∈ S, s x ≠ x) : q ∣ S.card := by
  let f : Function.End S := fun x => ⟨s x, hmap x x.2⟩
  have hval : ∀ (n : ℕ) (x : S), ((f^[n] x : S) : α) = s^[n] x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
  have hf : f ^ q ^ 1 = 1 := by
    rw [pow_one]
    funext x
    apply Subtype.ext
    show ((f^[q] x : S) : α) = x
    rw [hval]; exact hiter x x.2
  have h := Equiv.Perm.card_fixedPoints_modEq hf
  have hempty : IsEmpty (Function.fixedPoints f) := by
    constructor
    rintro ⟨x, hx⟩
    exact hfp x x.2 (congrArg Subtype.val hx)
  rw [Fintype.card_coe, Fintype.card_eq_zero] at h
  exact (Nat.modEq_zero_iff_dvd).mp h

lemma mem_ne (D : Data p c m) {y x : ZMod p} (hy : y ≠ 0) (hx : (x * (1 - x)) ^ m = y) :
    x ≠ 0 ∧ 1 - x ≠ 0 := by
  constructor
  · rintro rfl; apply hy; rw [← hx]; simp [D.m_pos]
  · intro h; apply hy; rw [← hx, h]; simp [D.m_pos]

lemma three_dvd_cnt (D : Data p c m) {y : ZMod p} (hy0 : y ≠ 0) (hy1 : y ≠ 1) :
    3 ∣ cnt p m y := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine dvd_card_of_fpf _ (fun x => (1 - x)⁻¹) 3 ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hx0, hx1⟩ := mem_ne D hy0 hx.2
    refine ⟨mem_univ _, ?_⟩
    have e : (1 - x)⁻¹ * (1 - (1 - x)⁻¹) = x * (1 - x) * (-((1 - x)⁻¹) ^ 3) := by
      field_simp; ring
    have hz : ((1 - x)⁻¹) ^ (3 * m) = 1 := by
      rw [show 3 * m = p - 1 from by have := D.hm; omega]
      exact ZMod.pow_card_sub_one_eq_one (inv_ne_zero hx1)
    rw [e, mul_pow, hx.2, D.hmE.neg_pow, ← pow_mul, hz, mul_one]
  · intro x hx
    rw [mem_filter] at hx
    obtain ⟨hx0, hx1⟩ := mem_ne D hy0 hx.2
    show (1 - (1 - (1 - x)⁻¹)⁻¹)⁻¹ = x
    have h1 : 1 - (1 - x)⁻¹ = -x * (1 - x)⁻¹ := by field_simp; ring
    rw [h1, mul_inv, inv_inv]
    have h2 : 1 - (-x)⁻¹ * (1 - x) = x⁻¹ := by
      rw [neg_inv.symm]; field_simp; ring
    rw [h2, inv_inv]
  · intro x hx hfix
    rw [mem_filter] at hx
    obtain ⟨hx0, hx1⟩ := mem_ne D hy0 hx.2
    apply hy1
    have h := inv_mul_cancel₀ hx1
    rw [show (1 - x)⁻¹ = x from hfix] at h
    rw [← hx.2, h, one_pow]

lemma cnt_mod_two (D : Data p c m) (y : ZMod p) :
    cnt p m y % 2 = if ((2 : ZMod p)⁻¹ * (1 - 2⁻¹)) ^ m = y then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  set S := univ.filter fun x : ZMod p => (x * (1 - x)) ^ m = y with hS
  have h2i : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ D.h2
  have hhalf : ∀ x : ZMod p, 1 - x = x → x = 2⁻¹ := by
    intro x h
    apply eq_inv_of_mul_eq_one_left
    linear_combination -h
  have hdvd : 2 ∣ (S.erase 2⁻¹).card := by
    refine dvd_card_of_fpf _ (fun x => 1 - x) 2 ?_ ?_ ?_
    · intro x hx
      rw [mem_erase, hS, mem_filter] at hx ⊢
      refine ⟨fun h => hx.1 ?_, mem_univ _, ?_⟩
      · linear_combination -h - h2i
      · rw [show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]; exact hx.2.2
    · intro x _; show 1 - (1 - x) = x; ring
    · intro x hx h; rw [mem_erase] at hx; exact hx.1 (hhalf x h)
  by_cases hmem : ((2 : ZMod p)⁻¹ * (1 - 2⁻¹)) ^ m = y
  · have hin : (2 : ZMod p)⁻¹ ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, hmem⟩
    have hc := card_erase_add_one hin
    rw [if_pos hmem]; show S.card % 2 = 1; omega
  · have hin : (2 : ZMod p)⁻¹ ∉ S := by
      rw [hS, mem_filter]; exact fun h => hmem h.2
    rw [erase_eq_of_notMem hin] at hdvd
    rw [if_neg hmem]; show S.card % 2 = 0; omega

lemma cnt_total (D : Data p c m) : cnt p m 1 + cnt p m c + cnt p m (c ^ 2) + 2 = p := by
  have h := sum_tau D (1 : ℤ)
  have key : ∀ x : ZMod p, tau c (1 : ℤ) ((x * (1 - x)) ^ m)
      = 1 - (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0) := by
    intro x
    by_cases h0 : x = 0
    · subst h0; simp [D.m_pos, tau_zero _ D]
    · by_cases h1 : x = 1
      · subst h1; simp [D.m_pos, tau_zero _ D]
      · have : x * (1 - x) ≠ 0 := mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1))
        rcases D.pow_mem' this with h | h | h <;> rw [h] <;>
          simp [h0, h1, tau_one, tau_c _ D, tau_csq _ D]
  simp_rw [key] at h
  rw [sum_sub_distrib, sum_sub_distrib] at h
  simp at h
  omega

lemma exists_noncube (D : Data p c m) : ∃ x : ZMod p, x ^ m = c ∨ x ^ m = c ^ 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have ho : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hm := D.hm
  have hm0 := D.m_pos
  have hlt : m < orderOf g := by rw [ho]; omega
  have hne : g ^ m ≠ 1 := pow_ne_one_of_lt_orderOf D.m_pos hlt
  refine ⟨(g : ZMod p), ?_⟩
  rcases D.pow_mem' g.ne_zero with h | h
  · exfalso; apply hne; apply Units.ext; push_cast; exact h
  · exact h

lemma wsq_rel {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (w ^ 2) ^ 2 + w ^ 2 + 1 = 0 := by linear_combination (w ^ 2 - w + 1) * hw

section chars
variable {R : Type*} [CommRing R]

lemma mkChar_ne_one (D : Data p c m) {w : R} (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1)
    (hw2 : w ^ 2 ≠ 1) : mkChar D w hw ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := exists_noncube D
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow D.m_pos] at hx
    rcases hx with hx | hx
    · exact D.c_ne_zero hx.symm
    · exact D.csq_ne_zero hx.symm
  have h1 : mkChar D w hw x = 1 := by
    rw [h]; exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)
  rw [mkChar_apply] at h1
  rcases hx with hx | hx <;> rw [hx] at h1
  · rw [tau_c _ D] at h1; exact hw1 h1
  · rw [tau_csq _ D] at h1; exact hw2 h1

lemma mkChar_sq (D : Data p c m) {w : R} (hw : w ^ 2 + w + 1 = 0) :
    mkChar D w hw * mkChar D w hw = mkChar D (w ^ 2) (wsq_rel hw) := by
  ext u
  rw [MulChar.mul_apply, mkChar_apply, mkChar_apply]
  rcases D.pow_mem' u.ne_zero with h | h | h <;> rw [h]
  · simp [tau_one]
  · rw [tau_c _ D, tau_c _ D]; ring
  · rw [tau_csq _ D, tau_csq _ D]; ring

lemma mkChar_inv (D : Data p c m) {w : R} (hw : w ^ 2 + w + 1 = 0) :
    (mkChar D w hw)⁻¹ = mkChar D (w ^ 2) (wsq_rel hw) := by
  symm; apply eq_inv_of_mul_eq_one_left
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hw
  ext u
  rw [MulChar.mul_apply, mkChar_apply, mkChar_apply, MulChar.one_apply_coe]
  rcases D.pow_mem' u.ne_zero with h | h | h <;> rw [h]
  · simp [tau_one]
  · rw [tau_c _ D, tau_c _ D]; linear_combination hw3
  · rw [tau_csq _ D, tau_csq _ D]; linear_combination (w ^ 3 + 1) * hw3

end chars

lemma norm_eq (D : Data p c m) :
    ((cnt p m 1 : ℤ) - cnt p m (c ^ 2)) ^ 2
      - ((cnt p m 1 : ℤ) - cnt p m (c ^ 2)) * ((cnt p m c : ℤ) - cnt p m (c ^ 2))
      + ((cnt p m c : ℤ) - cnt p m (c ^ 2)) ^ 2 = p := by
  obtain ⟨ω, hprim⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩
  have hω3 : ω ^ 3 = 1 := hprim.pow_eq_one
  have hω1 : ω ≠ 1 := hprim.ne_one (by norm_num)
  have hw : ω ^ 2 + ω + 1 = 0 := by
    have : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hω1)
  have hω2 : ω ^ 2 ≠ 1 := by
    intro h; apply hω1; linear_combination hω3 - ω * h
  have hω4 : (ω ^ 2) ^ 2 ≠ 1 := by
    intro h; apply hω1; linear_combination h - ω * hω3
  have hch : ringChar ℂ ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ringChar.eq_zero]; exact hp.out.ne_zero.symm
  have hχ := mkChar_ne_one D hw hω1 hω2
  have hχχ : mkChar D ω hw * mkChar D ω hw ≠ 1 := by
    rw [mkChar_sq]; exact mkChar_ne_one D _ hω2 hω4
  have h := jacobiSum_mul_jacobiSum_inv hch hχ hχ hχχ
  rw [mkChar_inv, jacobi_mkChar, jacobi_mkChar, ZMod.card] at h
  have key : (((((cnt p m 1 : ℤ) - cnt p m (c ^ 2)) ^ 2
      - ((cnt p m 1 : ℤ) - cnt p m (c ^ 2)) * ((cnt p m c : ℤ) - cnt p m (c ^ 2))
      + ((cnt p m c : ℤ) - cnt p m (c ^ 2)) ^ 2 : ℤ)) : ℂ) = ((p : ℤ) : ℂ) := by
    push_cast
    linear_combination h - ((cnt p m c : ℂ) ^ 2 * (ω - 1)
      + (cnt p m (c ^ 2) : ℂ) ^ 2 * (ω ^ 3 + 1) * (ω - 1) + (cnt p m 1 : ℂ) * cnt p m c
      + (cnt p m 1 : ℂ) * cnt p m (c ^ 2) * (ω ^ 2 - ω + 1)
      + (cnt p m c : ℂ) * cnt p m (c ^ 2) * (ω ^ 3 - ω + 1)) * hw
  exact_mod_cast key

lemma qr7 (hp4 : p % 4 = 3) (hp7 : p % 7 = 1) : (7 : ZMod p) ^ (p / 2) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h := legendreSym.quadratic_reciprocity_three_mod_four (p := 7) (q := p) (by norm_num) hp4
  have h1 : legendreSym 7 (p : ℤ) = 1 := by
    rw [legendreSym.mod, show ((p : ℤ) % ((7 : ℕ) : ℤ)) = 1 from by omega, legendreSym.at_one]
  have h2 := legendreSym.eq_pow p ((7 : ℕ) : ℤ)
  rw [h, h1] at h2
  push_cast at h2
  exact h2.symm

omit hp in
lemma cast_mod_seven {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (q : ℕ) (hq : q % 7 = 1) :
    (q : K) = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, q = 7 * k + 1 := ⟨q / 7, by omega⟩
  rw [hk]; push_cast; linear_combination (k : K) * h7

omit hp in
lemma cast_jac_seven {K : Type*} [CommRing K] (h7 : (7 : K) = 0) (n0 n1 n2 : ℕ)
    (hJ : ((n0 : ℤ) + 2 * n1 + 4 * n2) % 7 = 2) :
    (n0 : K) + n1 * 2 + n2 * 2 ^ 2 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (n0 : ℤ) + 2 * n1 + 4 * n2 = 7 * k + 2 :=
    ⟨((n0 : ℤ) + 2 * n1 + 4 * n2) / 7, by omega⟩
  have := congrArg (Int.cast : ℤ → K) hk
  push_cast at this
  linear_combination this + (k : K) * h7

lemma seven_pow (D : Data p c m) (hp7 : p % 7 = 1)
    (hJ : ((cnt p m 1 : ℤ) + 2 * cnt p m c + 4 * cnt p m (c ^ 2)) % 7 = 2) :
    (7 : ZMod p) ^ m = c := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hpne : p ≠ 7 := by rintro rfl; simp at hp7
  have hch : ringChar (ZMod 7) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]; exact hpne.symm
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) (ZMod 7) hch
  let K := CyclotomicField ψ.n (ZMod 7)
  have : CharP K 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) K).injective 7
  have h7K : (7 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 7
  have h1K : (1 : K) ≠ 0 := one_ne_zero
  have hpK : (p : K) = 1 := cast_mod_seven h7K p hp7
  have hw : (2 : K) ^ 2 + 2 + 1 = 0 := by linear_combination h7K
  have hw1 : (2 : K) ≠ 1 := by intro h; apply h1K; linear_combination h
  have hw2 : (2 : K) ^ 2 ≠ 1 := by intro h; apply h1K; linear_combination h7K - 2 * h
  have hw4 : ((2 : K) ^ 2) ^ 2 ≠ 1 := by intro h; apply h1K; linear_combination h - 2 * h7K
  have h20 : (2 : K) ≠ 0 := by intro h; apply h1K; linear_combination h7K - 3 * h
  have hsq : mkChar D (2 : K) hw * mkChar D (2 : K) hw = mkChar D ((2 : K) ^ 2) (wsq_rel hw) :=
    mkChar_sq D hw
  have hinv : (mkChar D (2 : K) hw)⁻¹ = mkChar D ((2 : K) ^ 2) (wsq_rel hw) := mkChar_inv D hw
  have hχ1ne : mkChar D (2 : K) hw ≠ 1 := mkChar_ne_one D hw hw1 hw2
  have hχ2ne : mkChar D ((2 : K) ^ 2) (wsq_rel hw) ≠ 1 := mkChar_ne_one D _ hw2 hw4
  have hJK : jacobiSum (mkChar D (2 : K) hw) (mkChar D (2 : K) hw) = 2 := by
    rw [jacobi_mkChar]
    exact cast_jac_seven h7K _ _ _ hJ
  obtain ⟨χ1, hχ1⟩ : ∃ χ : MulChar (ZMod p) K, χ = mkChar D (2 : K) hw := ⟨_, rfl⟩
  obtain ⟨χ2, hχ2⟩ : ∃ χ : MulChar (ZMod p) K, χ = mkChar D ((2 : K) ^ 2) (wsq_rel hw) :=
    ⟨_, rfl⟩
  rw [← hχ1, ← hχ2] at hsq
  rw [← hχ1, ← hχ2] at hinv
  rw [← hχ1] at hχ1ne hJK
  rw [← hχ2] at hχ2ne
  obtain ⟨g, hg⟩ : ∃ g : K, g = gaussSum χ1 ψ.char := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : K, g = gaussSum χ2 ψ.char := ⟨_, rfl⟩
  have e1 : g2 * 2 = g * g := by
    have := jacobiSum_mul_nontrivial (χ := χ1) (φ := χ1) (by rw [hsq]; exact hχ2ne) ψ.char
    rwa [hsq, hJK, ← hg, ← hg2] at this
  have e2 : g * g2 = 1 := by
    have h := gaussSum_mul_gaussSum_eq_card hχ1ne ψ.prim
    rw [hinv, AddChar.inv_mulShift, ZMod.card, hpK] at h
    have h' := gaussSum_mulShift χ2 ψ.char (-1 : (ZMod p)ˣ)
    have hneg : χ2 ((-1 : (ZMod p)ˣ) : ZMod p) = 1 := by
      rw [hχ2, mkChar_apply]; push_cast; rw [D.hmE.neg_one_pow, tau_one]
    rw [hneg, one_mul] at h'
    push_cast at h'
    rw [h', ← hg, ← hg2] at h; exact h
  have g3 : g ^ 3 = 2 := by linear_combination (-g) * e1 + 2 * e2
  have g0 : g ≠ 0 := by
    intro h; rw [h] at g3; apply h20; rw [← g3]; ring
  have hfrob := gaussSum_frob 7 χ1 ψ.char
  have hχ7 : χ1 ^ 7 = χ1 := by
    have h3 : χ1 ^ 3 = 1 := by rw [pow_succ, pow_two, hsq, ← hinv, inv_mul_cancel]
    calc χ1 ^ 7 = (χ1 ^ 3) ^ 2 * χ1 := by rw [← pow_mul, ← pow_succ]
      _ = χ1 := by rw [h3, one_pow, one_mul]
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((7 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hpne ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).mp h')
  have hshift := gaussSum_mulShift χ1 ψ.char (Units.mk0 7 h7ne)
  rw [hχ7, AddChar.pow_mulShift] at hfrob
  simp only [Units.val_mk0] at hshift
  rw [show ((7 : ℕ) : ZMod p) = 7 from by norm_num] at hfrob
  rw [← hfrob, ← hg] at hshift
  have hval : χ1 7 = 2 := by
    have h6 : χ1 7 * g ^ 6 = 1 := by
      apply mul_right_cancel₀ g0; linear_combination hshift
    have g6 : g ^ 6 = 4 := by linear_combination (g ^ 3 + 2) * g3
    rw [g6] at h6
    linear_combination 2 * h6 - χ1 7 * h7K
  rw [hχ1, mkChar_apply] at hval
  rcases D.pow_mem 7 with h | h | h | h
  · rw [h, tau_zero _ D] at hval; exact absurd hval.symm h20
  · rw [h, tau_one] at hval; exact absurd hval.symm hw1
  · exact h
  · rw [h, tau_csq _ D] at hval; exfalso; apply h20; linear_combination hval

end general

lemma units_cases (u v : ℤ) (h : u ^ 2 - u * v + v ^ 2 = 1) :
    (u = 1 ∧ v = 0) ∨ (u = -1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = -1) ∨
      (u = 1 ∧ v = 1) ∨ (u = -1 ∧ v = -1) := by
  have hv : -1 ≤ v ∧ v ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * u - v)]
  have hu : -1 ≤ u ∧ u ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * v - u)]
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hu1, hu2⟩ := hu
  interval_cases u <;> interval_cases v <;> simp_all

lemma six_cases (A B c0 : ℤ) (hdiv : (c0 ^ 2 + c0 + 1) ∣ A + B * c0) (hpos : 0 < c0 ^ 2 + c0 + 1)
    (hn : A ^ 2 - A * B + B ^ 2 = c0 ^ 2 + c0 + 1) :
    ∃ u v : ℤ, u ^ 2 - u * v + v ^ 2 = 1 ∧ A = u * c0 + v ∧ B = v * c0 + v - u := by
  obtain ⟨v, hv⟩ := hdiv
  have hP0 : (c0 ^ 2 + c0 + 1 : ℤ) ≠ 0 := hpos.ne'
  have hA : A = (v * (c0 + 1) - B) * c0 + v := by
    apply mul_left_cancel₀ hP0; linear_combination (c0 ^ 2 + c0 + 1) * hv
  refine ⟨v * (c0 + 1) - B, v, ?_, hA, by ring⟩
  apply mul_left_cancel₀ hP0
  rw [hA] at hn
  linear_combination hn

/-- The core congruence, as an identity in `ZMod p`. -/
lemma core (t p : ℕ) [hp : Fact p.Prime] (hpt : p = 7056 * t ^ 2 + 1092 * t + 43) :
    ((((p - 1) / 2).choose ((p - 1) / 3) : ℕ) : ZMod p) * 7 ^ ((p - 1) / 6)
      = ((168 * t + 13 : ℕ) : ZMod p) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, f = 1176 * t ^ 2 + 182 * t + 7 := ⟨_, rfl⟩
  have hp6 : p = 6 * f + 1 := by rw [hpt, hf]; ring
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = t ^ 2 := ⟨_, rfl⟩
  rw [← hT] at hpt
  have e2 : (p - 1) / 2 = 3 * f := by omega
  have e3 : (p - 1) / 3 = 2 * f := by omega
  have e6 : (p - 1) / 6 = f := by omega
  rw [e2, e3, e6]
  obtain ⟨c, hcdef⟩ : ∃ c : ZMod p, c = ((84 * t + 6 : ℕ) : ZMod p) := ⟨_, rfl⟩
  have hc : c ^ 2 + c + 1 = 0 := by
    have h0 : ((7056 * T + 1092 * t + 43 : ℕ) : ZMod p) = 0 := by
      rw [← hpt]; exact ZMod.natCast_self p
    rw [hT] at h0
    rw [hcdef]; push_cast at h0 ⊢; linear_combination h0
  have hsmall : ∀ k : ℕ, 0 < k → k < 43 → ((k : ℕ) : ZMod p) ≠ 0 := by
    intro k hk0 hk h
    have := Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff _ _).mp h)
    omega
  have D : Data p c (2 * f) :=
    { hc := hc
      h3 := by have := hsmall 3 (by norm_num) (by norm_num); exact_mod_cast this
      h2 := by have := hsmall 2 (by norm_num) (by norm_num); exact_mod_cast this
      hm := by omega
      hmE := even_two_mul f }
  obtain ⟨n0, hn0⟩ : ∃ n : ℕ, n = cnt p (2 * f) 1 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n : ℕ, n = cnt p (2 * f) c := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n : ℕ, n = cnt p (2 * f) (c ^ 2) := ⟨_, rfl⟩
  have s1 : (n0 : ZMod p) + n1 * c + n2 * c ^ 2 = 0 := by
    rw [hn0, hn1, hn2]; exact (sumF1 D).symm.trans (sum_m D)
  have s2 : (n0 : ZMod p) + n1 * c ^ 2 + n2 * (c ^ 2) ^ 2
      = -(((2 * (2 * f)).choose (2 * f) : ℕ) : ZMod p) := by
    rw [hn0, hn1, hn2]; exact (sumF2 D).symm.trans (sum_2m D)
  have eC := choose_eq D (3 * f) (by omega)
  have hnorm := norm_eq D
  rw [← hn0, ← hn1, ← hn2] at hnorm
  have htot := cnt_total D
  rw [← hn0, ← hn1, ← hn2] at htot
  have h3n1 : 3 ∣ n1 := by rw [hn1]; exact three_dvd_cnt D D.c_ne_zero D.c_ne_one
  have h3n2 : 3 ∣ n2 := by rw [hn2]; exact three_dvd_cnt D D.csq_ne_zero D.csq_ne_one
  -- the integer `c0 = 84 t + 6`
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, c0 = 84 * (t : ℤ) + 6 := ⟨_, rfl⟩
  have hc0F : ((c0 : ℤ) : ZMod p) = c := by rw [hc0, hcdef]; push_cast; ring
  have hpc0 : (p : ℤ) = c0 ^ 2 + c0 + 1 := by rw [hpt, hT, hc0]; push_cast; ring
  have hdiv : (c0 ^ 2 + c0 + 1) ∣ ((n0 : ℤ) - n2) + ((n1 : ℤ) - n2) * c0 := by
    rw [← hpc0, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hc0F]
    linear_combination s1 - (n2 : ZMod p) * hc
  rw [hpc0] at hnorm
  obtain ⟨u, v, huv, hA, hB⟩ := six_cases _ _ c0 hdiv (by rw [← hpc0]; exact_mod_cast hp.out.pos)
    hnorm
  have hAB : (n0 : ℤ) - n2 = -c0 - 1 ∧ (n1 : ℤ) - n2 = -c0 := by
    rcases units_cases u v huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨hA', hB'⟩ := hAB
  -- parity: 2 is a cube
  have h2i : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ D.h2
  have hz0 : (2 : ZMod p)⁻¹ * (1 - 2⁻¹) ≠ 0 := by
    intro h
    have : (1 : ZMod p) = 0 := by linear_combination 4 * h + (2 * (2 : ZMod p)⁻¹ - 1) * h2i
    exact one_ne_zero this
  have p0 := cnt_mod_two D 1
  have p1 := cnt_mod_two D c
  have p2 := cnt_mod_two D (c ^ 2)
  rw [← hn0] at p0
  rw [← hn1] at p1
  rw [← hn2] at p2
  have hz : ((2 : ZMod p)⁻¹ * (1 - 2⁻¹)) ^ (2 * f) = 1 := by
    rcases D.pow_mem' hz0 with h | h | h
    · exact h
    · rw [h, if_neg D.c_ne_one] at p0
      rw [h, if_neg D.csq_ne_c.symm] at p2
      omega
    · rw [h, if_neg D.csq_ne_c] at p1
      rw [h, if_pos rfl] at p2
      omega
  have h4 : (4 : ZMod p) ^ (2 * f) = 1 := by
    have : ((2 : ZMod p)⁻¹ * (1 - 2⁻¹) * 4) ^ (2 * f) = 1 := by
      rw [show (2 : ZMod p)⁻¹ * (1 - 2⁻¹) * 4 = 1 from by
        linear_combination -(2 * (2 : ZMod p)⁻¹ - 1) * h2i, one_pow]
    rwa [mul_pow, hz, one_mul] at this
  rw [h4, mul_one] at eC
  have hn0F : (n0 : ZMod p) = n2 - c - 1 := by
    have := congrArg (Int.cast : ℤ → ZMod p) hA'
    push_cast at this; rw [hc0F] at this; linear_combination this
  have hn1F : (n1 : ZMod p) = n2 - c := by
    have := congrArg (Int.cast : ℤ → ZMod p) hB'
    push_cast at this; rw [hc0F] at this; linear_combination this
  have hC : (((3 * f).choose (2 * f) : ℕ) : ZMod p) = c + 2 := by
    linear_combination eC + s2 - hn0F - c ^ 2 * hn1F
      - ((n2 : ZMod p) * (c ^ 2 - c + 1) - (c - 1)) * hc
  -- the character of 7
  have h7m : (7 : ZMod p) ^ (2 * f) = c := by
    refine seven_pow D (by omega) ?_
    rw [← hn0, ← hn1, ← hn2]; omega
  have h7q : (7 : ZMod p) ^ (3 * f) = -1 := by
    have := qr7 (p := p) (by omega) (by omega)
    rwa [show p / 2 = 3 * f from by omega] at this
  have h7f : (7 : ZMod p) ^ f = c + 1 := by
    have h : c * (7 : ZMod p) ^ f = -1 := by
      rw [← h7m, ← pow_add, show 2 * f + f = 3 * f from by ring]; exact h7q
    linear_combination c ^ 2 * h - (7 : ZMod p) ^ f * D.c_cube - hc
  have hcc : c = 84 * (t : ZMod p) + 6 := by rw [hcdef]; push_cast; ring
  push_cast
  linear_combination (7 : ZMod p) ^ f * hC + (c + 2) * h7f + hc + 2 * hcc

end OMA.A399358H2

theorem OMA.solution : OMA.R_oeis_a399358_R1.H2 := by
  intro t p hp
  have : Fact p.Prime := ⟨hp⟩
  have h := OMA.A399358H2.core t p rfl
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at h ⊢
  exact h
