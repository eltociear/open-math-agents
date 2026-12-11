import OMAStatements.S_mo_395954

namespace OMA.P395954
open OMA.S_mo_395954

lemma amgm3 (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
  nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
    mul_nonneg hz.le (sq_nonneg (x - y)),
    mul_nonneg (add_nonneg (add_nonneg hx.le hy.le) hz.le)
      (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]

lemma amgm3_eq (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : (x + y + z) ^ 3 = 27 * (x * y * z)) : x = y ∧ y = z := by
  have h1 : x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg hx.le (sq_nonneg (y - z)), mul_nonneg hy.le (sq_nonneg (z - x)),
      mul_nonneg hz.le (sq_nonneg (x - y)),
      mul_nonneg (add_nonneg (add_nonneg hx.le hy.le) hz.le)
        (add_nonneg (add_nonneg (sq_nonneg (x - y)) (sq_nonneg (y - z))) (sq_nonneg (z - x)))]
  have a1 := mul_nonneg hx.le (sq_nonneg (y - z))
  have a2 := mul_nonneg hy.le (sq_nonneg (z - x))
  have a3 := mul_nonneg hz.le (sq_nonneg (x - y))
  have e3 : z * (x - y) ^ 2 = 0 := by linarith
  have e1 : x * (y - z) ^ 2 = 0 := by linarith
  rcases mul_eq_zero.1 e3 with h3 | h3
  · linarith
  rcases mul_eq_zero.1 e1 with h4 | h4
  · linarith
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h3
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h4
  constructor <;> linarith

lemma part1 (a b c A : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hA : 0 < A)
    (h : boxSurface a b c ≤ A) :
    (boxVolume a b c) ^ 2 ≤ (A / 6) ^ 3 ∧
      ((boxVolume a b c) ^ 2 = (A / 6) ^ 3 ↔
        a = Real.sqrt (A / 6) ∧ b = Real.sqrt (A / 6) ∧ c = Real.sqrt (A / 6)) := by
  unfold boxSurface at h
  unfold boxVolume
  have hab := mul_pos ha hb
  have hbc := mul_pos hb hc
  have hca := mul_pos hc ha
  have key := amgm3 (a * b) (b * c) (c * a) hab hbc hca
  have hS : 0 < a * b + b * c + c * a := by positivity
  have hS6 : (a * b + b * c + c * a) / 3 ≤ A / 6 := by linarith
  have hV : (a * b * c) ^ 2 = (a * b) * (b * c) * (c * a) := by ring
  have hle1 : (a * b * c) ^ 2 ≤ ((a * b + b * c + c * a) / 3) ^ 3 := by
    rw [hV, div_pow]; rw [le_div_iff₀ (by norm_num)]; linarith
  have hle2 : ((a * b + b * c + c * a) / 3) ^ 3 ≤ (A / 6) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hS6 3
  refine ⟨hle1.trans hle2, ?_, ?_⟩
  · intro heq
    have e2 : ((a * b + b * c + c * a) / 3) ^ 3 = (A / 6) ^ 3 := le_antisymm hle2 (heq ▸ hle1)
    have e3 : (a * b + b * c + c * a) / 3 = A / 6 := by
      exact (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (3:ℕ) ≠ 0)).1 e2
    have e1 : (a * b * c) ^ 2 = ((a * b + b * c + c * a) / 3) ^ 3 := heq.trans e2.symm
    have e4 : (a * b + b * c + c * a) ^ 3 = 27 * ((a * b) * (b * c) * (c * a)) := by
      rw [← hV, e1]; ring
    obtain ⟨x1, x2⟩ := amgm3_eq _ _ _ hab hbc hca e4
    have hac : a = c := by
      have := mul_right_cancel₀ hb.ne' (by linarith [x1] : a * b = c * b); exact this
    have hba : b = a := by
      have := mul_right_cancel₀ hc.ne' (by linarith [x2] : b * c = a * c); exact this
    subst hac
    have hA6 : A / 6 = a ^ 2 := by rw [hba] at e3; nlinarith
    have hs : Real.sqrt (A / 6) = a := by rw [hA6, Real.sqrt_sq ha.le]
    rw [hs]; exact ⟨rfl, hba, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
    have : Real.sqrt (A / 6) ^ 2 = A / 6 := Real.sq_sqrt (by positivity)
    calc (Real.sqrt (A / 6) * Real.sqrt (A / 6) * Real.sqrt (A / 6)) ^ 2
        = (Real.sqrt (A / 6) ^ 2) ^ 3 := by ring
      _ = (A / 6) ^ 3 := by rw [this]

lemma netX (x y : ℝ) (h1 : 3 / 2 ≤ |x|) (h2 : |x| ≤ 2) (h3 : |y| ≤ 2 - |x|) : inCubeNet x y :=
  Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))

lemma netY (x y : ℝ) (h1 : 3 / 2 ≤ |y|) (h2 : |y| ≤ 2) (h3 : |x| ≤ 2 - |y|) : inCubeNet x y :=
  Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

lemma part2 :
    ((2 * Real.sqrt 2) ^ 2 = 8 ∧
      (∀ x y : ℝ, inCubeNet x y → inTiltedSquare x y) ∧
      (∀ u v : ℝ, |u| ≤ 1 / 2 → |v| ≤ 1 / 2 →
        inCubeNet (2 - u) v ∨
        inCubeNet (-2 - u) v ∨
        inCubeNet u (2 - v) ∨
        inCubeNet u (-2 - v))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · intro x y h
    unfold inTiltedSquare
    rcases h with ⟨h1, h2⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
      linarith
  · intro u v hu hv
    have hu1 := abs_le.1 hu
    have hv1 := abs_le.1 hv
    have au := abs_nonneg u
    have av := abs_nonneg v
    by_cases c1 : |v| ≤ u
    · left
      have : |2 - u| = 2 - u := abs_of_nonneg (by linarith)
      apply netX <;> rw [this] <;> linarith
    by_cases c2 : |v| ≤ -u
    · right; left
      have : |-2 - u| = 2 + u := by rw [abs_of_nonpos (by linarith)]; ring
      apply netX <;> rw [this] <;> linarith
    by_cases c3 : |u| ≤ v
    · right; right; left
      have : |2 - v| = 2 - v := abs_of_nonneg (by linarith)
      apply netY <;> rw [this] <;> linarith
    · right; right; right
      have hlu : u ≤ |u| := le_abs_self u
      have hlu' : -u ≤ |u| := neg_le_abs u
      have hlv : v ≤ |v| := le_abs_self v
      have hlv' : -v ≤ |v| := neg_le_abs v
      have hvneg : v < 0 := by
        rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases v with ⟨h', _⟩ | ⟨h', _⟩ <;>
          linarith
      have : |-2 - v| = 2 + v := by rw [abs_of_nonpos (by linarith)]; ring
      have hav : |v| = -v := abs_of_neg hvneg
      apply netY <;> rw [this] <;> try linarith
      rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

lemma part3a (a b c ε : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hε : 0 < ε) :
    ∃ (w : ℝ) (N M : ℕ), 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      c ≤ (N : ℝ) * w ∧ a ≤ (M : ℝ) * w ∧
      stripWrapArea a b w N M < boxSurface a b c + ε := by
  set w : ℝ := min 1 (ε / (4 * a + 4 * b + 2)) with hw
  have hw0 : 0 < w := lt_min one_pos (by positivity)
  have hw1 : w ≤ 1 := min_le_left _ _
  have hw2 : w ≤ ε / (4 * a + 4 * b + 2) := min_le_right _ _
  have hw3 : w * (4 * a + 4 * b + 2) ≤ ε := by
    rw [le_div_iff₀ (by positivity)] at hw2; linarith
  refine ⟨w, ⌈c / w⌉₊, ⌈a / w⌉₊, hw0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  · have := Nat.le_ceil (c / w); rwa [div_le_iff₀ hw0] at this
  · have := Nat.le_ceil (a / w); rwa [div_le_iff₀ hw0] at this
  · have hN : (⌈c / w⌉₊ : ℝ) * w < c + w := by
      have := Nat.ceil_lt_add_one (show 0 ≤ c / w by positivity)
      have h2 : (⌈c / w⌉₊ : ℝ) * w < (c / w + 1) * w := mul_lt_mul_of_pos_right this hw0
      rwa [add_mul, div_mul_cancel₀ _ hw0.ne', one_mul] at h2
    have hM : (⌈a / w⌉₊ : ℝ) * w < a + w := by
      have := Nat.ceil_lt_add_one (show 0 ≤ a / w by positivity)
      have h2 : (⌈a / w⌉₊ : ℝ) * w < (a / w + 1) * w := mul_lt_mul_of_pos_right this hw0
      rwa [add_mul, div_mul_cancel₀ _ hw0.ne', one_mul] at h2
    unfold stripWrapArea boxSurface
    have e : 2 * (a + b) * ((⌈c / w⌉₊ : ℝ) * w) + 2 * ((⌈a / w⌉₊ : ℝ) * (b * w + w ^ 2))
        = 2 * (a + b) * ((⌈c / w⌉₊ : ℝ) * w) + 2 * (((⌈a / w⌉₊ : ℝ) * w) * (b + w)) := by ring
    rw [e]
    have hbw : 0 < b + w := by linarith
    have t1 : 2 * (a + b) * ((⌈c / w⌉₊ : ℝ) * w) < 2 * (a + b) * (c + w) :=
      mul_lt_mul_of_pos_left hN (by positivity)
    have t2 : 2 * (((⌈a / w⌉₊ : ℝ) * w) * (b + w)) ≤ 2 * ((a + w) * (b + w)) := by
      have := mul_le_mul_of_nonneg_right hM.le hbw.le; linarith
    nlinarith

lemma part3b (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ (s w : ℝ) (N M : ℕ), 0 < s ∧ 0 < w ∧ 1 ≤ N ∧ 1 ≤ M ∧
      s ≤ (N : ℝ) * w ∧ s ≤ (M : ℝ) * w ∧
      stripWrapArea s s w N M ≤ A ∧
      (A / 6) * Real.sqrt (A / 6) - ε < boxVolume s s s := by
  set K := Real.sqrt (A / 6) with hK
  have hK0 : 0 < K := Real.sqrt_pos.2 (by positivity)
  have hK2 : K ^ 2 = A / 6 := Real.sq_sqrt (by positivity)
  have hK3 : 0 < K ^ 3 := by positivity
  set δ : ℝ := min (1 / 2) (ε / (6 * K ^ 3)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (6 * K ^ 3) := min_le_right _ _
  have hδ3 : δ * (6 * K ^ 3) ≤ ε := by rw [le_div_iff₀ (by positivity)] at hδ2; linarith
  set n : ℕ := ⌈1 / δ⌉₊ with hn
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hnR : (1 : ℝ) / δ ≤ n := Nat.le_ceil _
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnδ : 1 ≤ (n : ℝ) * δ := by rwa [div_le_iff₀ hδ0] at hnR
  set s := K * (1 - δ) with hs
  have hs0 : 0 < s := by apply mul_pos hK0; linarith
  set w := s / n with hw
  have hw0 : 0 < w := by positivity
  have hnw : (n : ℝ) * w = s := by rw [hw]; field_simp
  have hwle : w ≤ s * δ := by
    rw [hw, div_le_iff₀ hnpos]; nlinarith
  refine ⟨s, w, n, n, hs0, hw0, hn1, hn1, hnw.ge, hnw.ge, ?_, ?_⟩
  · unfold stripWrapArea
    have e : 2 * (s + s) * ((n : ℝ) * w) + 2 * ((n : ℝ) * (s * w + w ^ 2))
        = 6 * s ^ 2 + 2 * s * w := by
      have : (n : ℝ) * (s * w + w ^ 2) = s * ((n : ℝ) * w) + w * ((n : ℝ) * w) := by ring
      rw [this, hnw]; ring
    rw [e]
    have h1 : 2 * s * w ≤ 2 * s * (s * δ) := by
      apply mul_le_mul_of_nonneg_left hwle; positivity
    have h2 : s ^ 2 = K ^ 2 * (1 - δ) ^ 2 := by rw [hs]; ring
    have h3 : 6 * s ^ 2 + 2 * s * (s * δ) = K ^ 2 * ((1 - δ) ^ 2 * (6 + 2 * δ)) := by
      rw [show 6 * s ^ 2 + 2 * s * (s * δ) = s ^ 2 * (6 + 2 * δ) by ring, h2]; ring
    have h4 : (1 - δ) ^ 2 * (6 + 2 * δ) ≤ 6 := by nlinarith
    have h5 : K ^ 2 * ((1 - δ) ^ 2 * (6 + 2 * δ)) ≤ K ^ 2 * 6 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  · unfold boxVolume
    have e : s * s * s = K ^ 3 * (1 - δ) ^ 3 := by rw [hs]; ring
    rw [e, ← hK2]
    have h1 : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg δ) (by linarith : (0:ℝ) ≤ 3 - δ)]
    have h2 : K ^ 3 * (1 - 3 * δ) ≤ K ^ 3 * (1 - δ) ^ 3 := mul_le_mul_of_nonneg_left h1 hK3.le
    nlinarith

lemma heron_eq (a b c : ℝ) : heronArea a b c =
    Real.sqrt (semiperimeter a b c * (semiperimeter a b c - a) * (semiperimeter a b c - b) *
      (semiperimeter a b c - c)) := rfl

lemma heron_pos (a b c : ℝ) (h : IsTriangle a b c) : 0 < heronArea a b c := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  rw [heron_eq]; apply Real.sqrt_pos.2
  unfold semiperimeter
  have : 0 < (a + b + c) / 2 - a := by linarith
  have : 0 < (a + b + c) / 2 - b := by linarith
  have : 0 < (a + b + c) / 2 - c := by linarith
  have : 0 < (a + b + c) / 2 := by linarith
  positivity

lemma part4 (a b c d_a d_b d_c : ℝ) (h : IsTriangle a b c)
    (h1 : 0 ≤ d_a) (h2 : 0 ≤ d_b) (h3 : 0 ≤ d_c)
    (hsum : a * d_a + b * d_b + c * d_c = 2 * heronArea a b c) :
    min d_a (min d_b d_c) ≤ inradius a b c ∧
      (min d_a (min d_b d_c) = inradius a b c ↔
        d_a = inradius a b c ∧ d_b = inradius a b c ∧ d_c = inradius a b c) := by
  have hT := h
  obtain ⟨ha, hb, hc, -, -, -⟩ := h
  have hr : inradius a b c * (a + b + c) = 2 * heronArea a b c := by
    unfold inradius semiperimeter; field_simp
  set r := inradius a b c
  set m := min d_a (min d_b d_c)
  have m1 : m ≤ d_a := min_le_left _ _
  have m2 : m ≤ d_b := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ d_c := (min_le_right _ _).trans (min_le_right _ _)
  have hle : m ≤ r := by
    by_contra hc'
    push_neg at hc'
    nlinarith [mul_le_mul_of_nonneg_left m1 ha.le, mul_le_mul_of_nonneg_left m2 hb.le,
      mul_le_mul_of_nonneg_left m3 hc.le]
  refine ⟨hle, ?_, ?_⟩
  · intro hm
    rw [hm] at m1 m2 m3
    have e1 : a * (d_a - r) + b * (d_b - r) + c * (d_c - r) = 0 := by nlinarith
    have p1 := mul_nonneg ha.le (sub_nonneg.2 m1)
    have p2 := mul_nonneg hb.le (sub_nonneg.2 m2)
    have p3 := mul_nonneg hc.le (sub_nonneg.2 m3)
    have q1 : a * (d_a - r) = 0 := by linarith
    have q2 : b * (d_b - r) = 0 := by linarith
    have q3 : c * (d_c - r) = 0 := by linarith
    rcases mul_eq_zero.1 q1 with z | z; · linarith
    rcases mul_eq_zero.1 q2 with z' | z'; · linarith
    rcases mul_eq_zero.1 q3 with z'' | z''; · linarith
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3⟩
    simp only [m, e1, e2, e3, min_self]

lemma part5a (a b c : ℝ) (h : IsTriangle a b c) :
    3 * Real.sqrt 3 * (inradius a b c) ^ 2 ≤ heronArea a b c ∧
      (3 * Real.sqrt 3 * (inradius a b c) ^ 2 = heronArea a b c ↔ a = b ∧ b = c) := by
  obtain ⟨ha, hb, hc, h1, h2, h3⟩ := h
  set s := semiperimeter a b c with hs
  have hs' : s = (a + b + c) / 2 := rfl
  set x := s - a
  set y := s - b
  set z := s - c
  have hx : 0 < x := by simp only [x, hs']; linarith
  have hy : 0 < y := by simp only [y, hs']; linarith
  have hz : 0 < z := by simp only [z, hs']; linarith
  have hsum : s = x + y + z := by simp only [x, y, z, hs']; ring
  have hs0 : 0 < s := by rw [hsum]; positivity
  set P := s * x * y * z with hP
  have hP0 : 0 < P := by positivity
  have hH : heronArea a b c = Real.sqrt P := rfl
  have hr : inradius a b c = Real.sqrt P / s := rfl
  have hsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP0.le
  have h27 : Real.sqrt 27 = 3 * Real.sqrt 3 := by
    rw [show (27 : ℝ) = 3 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hL : 3 * Real.sqrt 3 * (inradius a b c) ^ 2 = Real.sqrt (27 * (P / s ^ 2) ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), h27, hr, div_pow, hsq]
  rw [hL, hH]
  have key : 27 * (P / s ^ 2) ^ 2 ≤ P ↔ 27 * (x * y * z) ≤ s ^ 3 := by
    rw [div_pow, ← pow_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    constructor
    · intro hh
      have h' : s * (P * (27 * (x * y * z))) ≤ s * (P * s ^ 3) := by
        have e1 : s * (P * (27 * (x * y * z))) = 27 * P ^ 2 := by rw [hP]; ring
        have e2 : s * (P * s ^ 3) = P * s ^ (2 * 2) := by ring
        rw [e1, e2]; exact hh
      exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h' hs0) hP0
    · intro hh
      calc 27 * P ^ 2 = (s * P) * (27 * (x * y * z)) := by rw [hP]; ring
        _ ≤ (s * P) * s ^ 3 := mul_le_mul_of_nonneg_left hh (by positivity)
        _ = P * s ^ (2 * 2) := by ring
  have keyEq : 27 * (P / s ^ 2) ^ 2 = P ↔ 27 * (x * y * z) = s ^ 3 := by
    rw [div_pow, ← pow_mul, mul_div_assoc', div_eq_iff (by positivity)]
    constructor
    · intro hh
      have h' : s * (P * (27 * (x * y * z))) = s * (P * s ^ 3) := by
        have e1 : s * (P * (27 * (x * y * z))) = 27 * P ^ 2 := by rw [hP]; ring
        have e2 : s * (P * s ^ 3) = P * s ^ (2 * 2) := by ring
        rw [e1, e2]; exact hh
      exact mul_left_cancel₀ hP0.ne' (mul_left_cancel₀ hs0.ne' h')
    · intro hh
      rw [hP]
      have : 27 * (s * x * y * z) ^ 2 = (s * x * y * z) * s * (27 * (x * y * z)) := by ring
      rw [this, hh]; ring
  have amg : 27 * (x * y * z) ≤ s ^ 3 := by rw [hsum]; exact amgm3 x y z hx hy hz
  refine ⟨Real.sqrt_le_sqrt (key.2 amg), ?_⟩
  rw [Real.sqrt_inj (by positivity) hP0.le, keyEq]
  constructor
  · intro hh
    rw [hsum] at hh
    obtain ⟨e1, e2⟩ := amgm3_eq x y z hx hy hz hh.symm
    simp only [x, y, z] at e1 e2
    constructor <;> linarith
  · rintro ⟨e1, e2⟩
    have : x = y := by simp only [x, y, e1]
    have : y = z := by simp only [y, z, e2]
    rw [hsum]; subst_vars; ring

lemma part5b (M : ℝ) (hM : 0 < M) :
    ∃ a b c : ℝ, IsTriangle a b c ∧ M * (inradius a b c) ^ 2 < heronArea a b c := by
  set c := min 1 (1 / M) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ 1 / M := min_le_right _ _
  have hMc : M * c ≤ 1 := by rw [le_div_iff₀ hM] at hc2; linarith
  refine ⟨1, 1, c, ⟨one_pos, one_pos, hc0, by linarith, by linarith, by linarith⟩, ?_⟩
  set s := semiperimeter 1 1 c with hs
  have hs' : s = 1 + c / 2 := by rw [hs]; unfold semiperimeter; ring
  set P := s * (s - 1) * (s - 1) * (s - c) with hP
  have hP' : P = (1 - c ^ 2 / 4) * (c / 2) ^ 2 := by rw [hP, hs']; ring
  have hP0 : 0 < P := by
    rw [hP']
    have : 0 < 1 - c ^ 2 / 4 := by nlinarith
    positivity
  have hH : heronArea 1 1 c = Real.sqrt P := rfl
  have hr : inradius 1 1 c = Real.sqrt P / s := rfl
  rw [hH, hr]
  set q := Real.sqrt P
  have hq0 : 0 < q := Real.sqrt_pos.2 hP0
  have hqle : q ≤ c / 2 := by
    have : P ≤ (c / 2) ^ 2 := by rw [hP']; nlinarith
    calc q ≤ Real.sqrt ((c / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = c / 2 := Real.sqrt_sq (by positivity)
  have hs1 : 1 ≤ s ^ 2 := by rw [hs']; nlinarith
  have key : M * q < s ^ 2 := by nlinarith
  have hs0 : 0 < s ^ 2 := by positivity
  rw [div_pow, mul_div_assoc', div_lt_iff₀ hs0]
  nlinarith

end OMA.P395954

/-- Elementary AM-GM / Heron-formula arguments and explicit witnesses for each clause. -/
theorem OMA.solution : type_of% @OMA.S_mo_395954.main := by
  refine ⟨OMA.P395954.part1, OMA.P395954.part2, ⟨OMA.P395954.part3a, OMA.P395954.part3b⟩,
    OMA.P395954.part4, ⟨OMA.P395954.part5a, OMA.P395954.part5b⟩⟩
