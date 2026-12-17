import OMAStatements.S_mo_471894
import Mathlib

namespace OMA.P_mo_471894
open OMA.S_mo_471894

def r (a : Q) : ℚ := (a.num : ℚ) / (a.den : ℚ)

lemma den_pos' (a : Q) : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos

lemma r_add (a b : Q) : r (qAdd a b) = r a + r b := by
  have ha := (den_pos' a).ne'; have hb := (den_pos' b).ne'
  simp only [r, qAdd]; push_cast; field_simp

lemma r_mul (a b : Q) : r (qMul a b) = r a * r b := by
  have ha := (den_pos' a).ne'; have hb := (den_pos' b).ne'
  simp only [r, qMul]; push_cast; field_simp

lemma r_neg (a : Q) : r (qNeg a) = - r a := by
  simp only [r, qNeg]; push_cast; ring

lemma r_sub (a b : Q) : r (qSub a b) = r a - r b := by
  simp only [qSub, r_add, r_neg]; ring

lemma r_ofInt (n : ℤ) : r (qOfInt n) = n := by simp [r, qOfInt]

lemma r_ofNatPair (n d : ℕ) (hd : d > 0) : r (qOfNatPair n d hd) = (n : ℚ) / d := by
  simp [r, qOfNatPair]

lemma le_iff (a b : Q) : qLe a b ↔ r a ≤ r b := by
  have ha := den_pos' a; have hb := den_pos' b
  simp only [qLe, r]; rw [div_le_div_iff₀ ha hb]; constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

lemma lt_iff (a b : Q) : qLt a b ↔ r a < r b := by
  have ha := den_pos' a; have hb := den_pos' b
  simp only [qLt, r]; rw [div_lt_div_iff₀ ha hb]; constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

lemma eq_iff (a b : Q) : qEq a b ↔ r a = r b := by
  have ha := den_pos' a; have hb := den_pos' b
  simp only [qEq, r]; rw [div_eq_div_iff ha.ne' hb.ne']; constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

lemma r_dist2 (p q : QPt) : r (dist2 p q) = (r p.1 - r q.1) ^ 2 + (r p.2 - r q.2) ^ 2 := by
  simp only [dist2, r_add, r_mul, r_sub]; ring

lemma cvx (lo x y t : ℚ) (hx : lo ≤ x) (hy : lo ≤ y) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lo ≤ (1 - t) * x + t * y := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 hy)]

lemma cvx' (hi x y t : ℚ) (hx : x ≤ hi) (hy : y ≤ hi) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) * x + t * y ≤ hi := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hx), mul_nonneg h0 (sub_nonneg.2 hy)]

lemma box_convex (l1 u1 l2 u2 : Q) :
    IsConvex (fun p : QPt => qLe l1 p.1 ∧ qLe p.1 u1 ∧ qLe l2 p.2 ∧ qLe p.2 u2) := by
  intro p q hp hq t h0 h1
  obtain ⟨a1, a2, a3, a4⟩ := hp
  obtain ⟨b1, b2, b3, b4⟩ := hq
  simp only [le_iff, r_add, r_mul, r_sub, r_ofInt, Int.cast_zero, Int.cast_one] at *
  exact ⟨cvx _ _ _ _ a1 b1 h0 h1, cvx' _ _ _ _ a2 b2 h0 h1,
    cvx _ _ _ _ a3 b3 h0 h1, cvx' _ _ _ _ a4 b4 h0 h1⟩

def tr (c1 c2 : Q) (p : QPt) : QPt := ((qAdd p.1 c1, qAdd p.2 c2) : Q × Q)

lemma tr_iso (c1 c2 : Q) : IsIsometry (tr c1 c2) := by
  refine ⟨fun p q => ?_, fun y => ⟨((qSub y.1 c1, qSub y.2 c2) : Q × Q), ?_, ?_⟩⟩
  · rw [eq_iff, r_dist2, r_dist2]; simp only [tr, r_add]; ring
  · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring
  · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring

def ng (p : QPt) : QPt := ((qNeg p.1, qNeg p.2) : Q × Q)

lemma neg_iso : IsIsometry ng := by
  refine ⟨fun p q => ?_, fun y => ⟨((qNeg y.1, qNeg y.2) : Q × Q), ?_, ?_⟩⟩
  · rw [eq_iff, r_dist2, r_dist2]; simp only [ng, r_neg]; ring
  · rw [eq_iff]; simp only [ng, r_neg]; ring
  · rw [eq_iff]; simp only [ng, r_neg]; ring

end OMA.P_mo_471894

open OMA.S_mo_471894 OMA.P_mo_471894 in
/-- Map the custom rationals to ℚ; convexity is interval arithmetic, congruences are translations
and central inversion, and non-congruence follows from comparing squared diameters. -/
theorem OMA.solution : type_of% @OMA.S_mo_471894.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S u v c hS p q hp hq t h0 h1
    refine ⟨hS p q hp.1 hq.1 t h0 h1, ?_⟩
    have hp' := hp.2; have hq' := hq.2
    simp only [le_iff, r_add, r_mul, r_sub, r_ofInt, Int.cast_zero, Int.cast_one] at hp' hq' h0 h1 ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp'), mul_nonneg h0 (sub_nonneg.2 hq')]
  · intro a b m hm ha hab
    have hm0 : m > 0 := by omega
    rw [lt_iff, r_ofInt, Int.cast_zero] at ha
    rw [lt_iff] at hab
    have hM : (2 : ℚ) ≤ m := by exact_mod_cast hm
    refine ⟨box_convex _ _ _ _, fun j _ => ⟨box_convex _ _ _ _, ?_⟩,
      fun j _ => ⟨box_convex _ _ _ _, ?_⟩, ?_⟩
    · refine ⟨tr (qMul (qOfNatPair j m hm0) a) (qOfInt 0), tr_iso _ _, ?_, ?_⟩
      · intro p hp
        obtain ⟨a1, a2, a3, a4⟩ := hp
        simp only [vertStrip, tr, le_iff, r_add, r_mul, r_ofInt, r_ofNatPair, Int.cast_zero, Nat.cast_zero, zero_div, zero_mul, add_zero] at *
        push_cast at *
        have e : ((j : ℚ) + 1) / m * r a = 1 / m * r a + j / m * r a := by ring
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro q hq
        obtain ⟨a1, a2, a3, a4⟩ := hq
        refine ⟨((qSub q.1 (qMul (qOfNatPair j m hm0) a), qSub q.2 (qOfInt 0)) : Q × Q), ?_, ?_, ?_⟩
        · simp only [vertStrip, le_iff, r_sub, r_mul, r_ofInt, r_ofNatPair, Int.cast_zero, Nat.cast_zero, zero_div, zero_mul, sub_zero] at *
          push_cast at *
          have e : ((j : ℚ) + 1) / m * r a = 1 / m * r a + j / m * r a := by ring
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring
        · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring
    · refine ⟨tr (qOfInt 0) (qMul (qOfNatPair j m hm0) b), tr_iso _ _, ?_, ?_⟩
      · intro p hp
        obtain ⟨a1, a2, a3, a4⟩ := hp
        simp only [horizStrip, tr, le_iff, r_add, r_mul, r_ofInt, r_ofNatPair, Int.cast_zero, Nat.cast_zero, zero_div, zero_mul, add_zero] at *
        push_cast at *
        have e : ((j : ℚ) + 1) / m * r b = 1 / m * r b + j / m * r b := by ring
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
      · intro q hq
        obtain ⟨a1, a2, a3, a4⟩ := hq
        refine ⟨((qSub q.1 (qOfInt 0), qSub q.2 (qMul (qOfNatPair j m hm0) b)) : Q × Q), ?_, ?_, ?_⟩
        · simp only [horizStrip, le_iff, r_sub, r_mul, r_ofInt, r_ofNatPair, Int.cast_zero, Nat.cast_zero, zero_div, zero_mul, sub_zero] at *
          push_cast at *
          have e : ((j : ℚ) + 1) / m * r b = 1 / m * r b + j / m * r b := by ring
          refine ⟨by linarith, by linarith, by linarith, by linarith⟩
        · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring
        · rw [eq_iff]; simp only [tr, r_add, r_sub]; ring
    · rintro ⟨T, ⟨hT, _⟩, hmap, _⟩
      let p0 : QPt := ((qOfInt 0, qOfInt 0) : Q × Q)
      let q0 : QPt := ((qMul (qOfNatPair 1 m hm0) a, b) : Q × Q)
      have hp0 := hmap p0 (by
        simp only [p0, vertStrip, le_iff, r_mul, r_ofInt, r_ofNatPair]; push_cast
        refine ⟨by simp, ?_, le_refl _, by linarith⟩
        have : (0:ℚ) ≤ 1 / m * r a := by positivity
        simpa using this)
      have hq0 := hmap q0 (by
        simp only [q0, vertStrip, le_iff, r_mul, r_ofInt, r_ofNatPair]; push_cast
        refine ⟨?_, le_refl _, by linarith, le_refl _⟩
        have : (0:ℚ) ≤ 1 / m * r a := by positivity
        simpa using this)
      have hd := hT p0 q0
      rw [eq_iff, r_dist2, r_dist2] at hd
      obtain ⟨a1, a2, a3, a4⟩ := hp0
      obtain ⟨b1, b2, b3, b4⟩ := hq0
      simp only [le_iff, r_mul, r_ofInt, r_ofNatPair] at a1 a2 a3 a4 b1 b2 b3 b4
      push_cast at a1 a2 a3 a4 b1 b2 b3 b4
      have e1 : r p0.1 = 0 := by simp only [p0, r_ofInt, Int.cast_zero]
      have e2 : r p0.2 = 0 := by simp only [p0, r_ofInt, Int.cast_zero]
      have e3 : r q0.1 = 1 / m * r a := by simp only [q0, r_mul, r_ofNatPair]; push_cast; ring
      have e4 : r q0.2 = r b := by simp only [q0]
      simp only [e1, e2, e3, e4] at hd
      simp only [zero_div, zero_mul] at a3 b3
      set A := r a; set B := r b; set s : ℚ := 1 / m with hs
      have hs0 : 0 < s := by positivity
      have hs1 : s ≤ 1 / 2 := by rw [hs]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hx : (r (T p0).1 - r (T q0).1) ^ 2 ≤ A ^ 2 := by nlinarith
      have hy : (r (T p0).2 - r (T q0).2) ^ 2 ≤ (s * B) ^ 2 := by nlinarith
      have key : 0 < (B ^ 2 - A ^ 2) * (1 - s ^ 2) := by
        apply mul_pos <;> nlinarith
      nlinarith
  · intro k hk
    have hK : (1 : ℚ) ≤ k := by exact_mod_cast hk
    refine ⟨?_, ?_, ?_⟩
    · intro p q hp hq t h0 h1
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hp
      obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hq
      simp only [halfPos, unitSquare, le_iff, r_add, r_mul, r_sub, r_ofInt] at *
      push_cast at *
      refine ⟨⟨cvx _ _ _ _ a1 b1 h0 h1, cvx' _ _ _ _ a2 b2 h0 h1,
        cvx _ _ _ _ a3 b3 h0 h1, cvx' _ _ _ _ a4 b4 h0 h1⟩, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h1) a5, mul_nonneg h0 b5]
    · intro p q hp hq t h0 h1
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hp
      obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hq
      simp only [halfNeg, unitSquare, le_iff, r_add, r_mul, r_sub, r_ofInt] at *
      push_cast at *
      refine ⟨⟨cvx _ _ _ _ a1 b1 h0 h1, cvx' _ _ _ _ a2 b2 h0 h1,
        cvx _ _ _ _ a3 b3 h0 h1, cvx' _ _ _ _ a4 b4 h0 h1⟩, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_nonneg.2 a5), mul_nonneg h0 (neg_nonneg.2 b5)]
    · refine ⟨_, neg_iso, ?_, ?_⟩
      · intro p hp
        obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hp
        simp only [ng, halfNeg, unitSquare, le_iff, r_add, r_mul, r_neg, r_ofInt] at *
        push_cast at *
        refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
      · intro q hq
        refine ⟨((qNeg q.1, qNeg q.2) : Q × Q), ?_, ?_, ?_⟩
        · obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hq
          simp only [halfPos, halfNeg, unitSquare, le_iff, r_add, r_mul, r_neg, r_ofInt] at *
          push_cast at *
          refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, by linarith⟩
        · rw [eq_iff]; simp only [ng, r_neg]; ring
        · rw [eq_iff]; simp only [ng, r_neg]; ring
  · intro k1 k2 hk1 hk12
    rintro ⟨T, ⟨hT, _⟩, hmap, _⟩
    have hK1 : (1 : ℚ) ≤ k1 := by exact_mod_cast hk1
    have hK12 : (k1 : ℚ) < k2 := by exact_mod_cast hk12
    have hk1pos : (0 : ℚ) < k1 := by linarith
    -- corners (1, -1/k1) and (-1, 1) of halfPos k1
    let q0 : QPt := ((qOfInt (-1), qOfInt 1) : Q × Q)
    let p1 : QPt := ((qOfInt 1, qNeg (qOfNatPair 1 k1 (by omega))) : Q × Q)
    have hp1 := hmap p1 (by
      simp only [p1, halfPos, unitSquare, le_iff, r_add, r_mul, r_neg, r_ofInt, r_ofNatPair]
      push_cast
      have h1 : (1 : ℚ) / k1 ≤ 1 := by rw [div_le_one hk1pos]; exact hK1
      have h2 : (k1 : ℚ) * (1 / k1) = 1 := by field_simp
      refine ⟨⟨by norm_num, le_refl _, by linarith, by
        have : (0:ℚ) ≤ 1 / k1 := by positivity
        linarith⟩, by nlinarith⟩)
    have hq0 := hmap q0 (by
      simp only [q0, halfPos, unitSquare, le_iff, r_add, r_mul, r_neg, r_ofInt]
      push_cast
      refine ⟨⟨le_refl _, by norm_num, by norm_num, le_refl _⟩, by nlinarith⟩)
    have hd := hT p1 q0
    rw [eq_iff, r_dist2, r_dist2] at hd
    obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hp1
    obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hq0
    simp only [halfPos, unitSquare, le_iff, r_add, r_mul, r_ofInt] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    push_cast at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
    have e1 : r p1.1 = 1 := by simp only [p1, r_ofInt, Int.cast_one]
    have e2 : r p1.2 = -(1 / k1) := by simp only [p1, r_neg, r_ofNatPair]; push_cast; ring
    have e3 : r q0.1 = -1 := by simp only [q0, r_ofInt]; push_cast; ring
    have e4 : r q0.2 = 1 := by simp only [q0, r_ofInt, Int.cast_one]
    simp only [e1, e2, e3, e4] at hd
    have hK2 : (0 : ℚ) < k2 := by linarith
    -- y-coordinates in halfPos k2 are ≥ -1/k2
    have ya : -(1 / (k2 : ℚ)) ≤ r (T p1).2 := by
      rw [neg_le, ← sub_nonneg]
      have : 0 ≤ (r (T p1).2 + 1 / k2) * k2 := by
        have e : (r (T p1).2 + 1 / k2) * k2 = r (T p1).1 + k2 * r (T p1).2 + (1 - r (T p1).1) := by
          field_simp; ring
        rw [e]; linarith
      have := nonneg_of_mul_nonneg_left this hK2
      linarith
    have yb : -(1 / (k2 : ℚ)) ≤ r (T q0).2 := by
      rw [neg_le, ← sub_nonneg]
      have : 0 ≤ (r (T q0).2 + 1 / k2) * k2 := by
        have e : (r (T q0).2 + 1 / k2) * k2 = r (T q0).1 + k2 * r (T q0).2 + (1 - r (T q0).1) := by
          field_simp; ring
        rw [e]; linarith
      have := nonneg_of_mul_nonneg_left this hK2
      linarith
    have hinv : (1 : ℚ) / k2 < 1 / k1 := one_div_lt_one_div_of_lt hk1pos hK12
    have hinv0 : (0 : ℚ) < 1 / k2 := by positivity
    have hx : (r (T p1).1 - r (T q0).1) ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hy : (r (T p1).2 - r (T q0).2) ^ 2 ≤ (1 + 1 / (k2 : ℚ)) ^ 2 :=
      sq_le_sq' (by linarith) (by linarith)
    have hlt : (1 + 1 / (k2 : ℚ)) ^ 2 < (1 + 1 / k1) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    have e5 : (-(1 / (k1 : ℚ)) - 1) ^ 2 = (1 + 1 / k1) ^ 2 := by ring
    have e6 : ((1 : ℚ) - -1) ^ 2 = 2 ^ 2 := by norm_num
    rw [e5, e6] at hd
    linarith
