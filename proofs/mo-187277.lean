import OMAStatements.S_mo_187277
import Mathlib

namespace OMA.P_mo_187277
open OMA.S_mo_187277

lemma signPow_add (a b : Int) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow; split_ifs <;> omega

lemma signPow_neg (a : Int) : signPow (-a) = signPow a := by
  unfold signPow; split_ifs <;> omega

lemma signPow_sq (a : Int) : signPow a * signPow a = 1 := by
  unfold signPow; split_ifs <;> norm_num

lemma en_append (p q : LPoly) : evalNeg1 (p ++ q) = evalNeg1 p + evalNeg1 q := by
  induction p with
  | nil => simp [evalNeg1]
  | cons x t ih => obtain ⟨c, e⟩ := x; simp only [List.cons_append, evalNeg1, ih]; ring

lemma e1_append (p q : LPoly) : eval1 (p ++ q) = eval1 p + eval1 q := by
  induction p with
  | nil => simp [eval1]
  | cons x t ih => obtain ⟨c, e⟩ := x; simp only [List.cons_append, eval1, ih]; ring

lemma en_map (c e : Int) (q : LPoly) :
    evalNeg1 (q.map (fun x => (c * x.1, e + x.2))) = c * signPow e * evalNeg1 q := by
  induction q with
  | nil => simp [evalNeg1]
  | cons x t ih =>
    obtain ⟨a, b⟩ := x; simp only [List.map_cons, evalNeg1, ih, signPow_add]; ring

lemma e1_map (c e : Int) (q : LPoly) :
    eval1 (q.map (fun x => (c * x.1, e + x.2))) = c * eval1 q := by
  induction q with
  | nil => simp [eval1]
  | cons x t ih =>
    obtain ⟨a, b⟩ := x; simp only [List.map_cons, eval1, ih]; ring

lemma en_mul (p q : LPoly) : evalNeg1 (lMul p q) = evalNeg1 p * evalNeg1 q := by
  induction p with
  | nil => simp [lMul, evalNeg1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x; simp only [lMul, en_append, en_map, ih, evalNeg1]; ring

lemma e1_mul (p q : LPoly) : eval1 (lMul p q) = eval1 p * eval1 q := by
  induction p with
  | nil => simp [lMul, eval1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x; simp only [lMul, e1_append, e1_map, ih, eval1]; ring

lemma en_inv (p : LPoly) : evalNeg1 (lInv p) = evalNeg1 p := by
  induction p with
  | nil => simp [lInv, evalNeg1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lInv, List.map_cons, evalNeg1, signPow_neg] at ih ⊢; rw [ih]

lemma e1_inv (p : LPoly) : eval1 (lInv p) = eval1 p := by
  induction p with
  | nil => simp [lInv, eval1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lInv, List.map_cons, eval1] at ih ⊢; rw [ih]

lemma en_shift (d : Int) (p : LPoly) : evalNeg1 (lShift d p) = signPow d * evalNeg1 p := by
  induction p with
  | nil => simp [lShift, evalNeg1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lShift, List.map_cons, evalNeg1, signPow_add] at ih ⊢; rw [ih]; ring

lemma e1_shift (d : Int) (p : LPoly) : eval1 (lShift d p) = eval1 p := by
  induction p with
  | nil => simp [lShift, eval1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lShift, List.map_cons, eval1] at ih ⊢; rw [ih]

lemma en_neg (p : LPoly) : evalNeg1 (lNeg p) = - evalNeg1 p := by
  induction p with
  | nil => simp [lNeg, evalNeg1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lNeg, List.map_cons, evalNeg1] at ih ⊢; rw [ih]; ring

lemma e1_neg (p : LPoly) : eval1 (lNeg p) = - eval1 p := by
  induction p with
  | nil => simp [lNeg, eval1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [lNeg, List.map_cons, eval1] at ih ⊢; rw [ih]; ring

lemma en_sum (p : LPoly) (S : Finset Int) (hS : ∀ x ∈ p, x.2 ∈ S) :
    evalNeg1 p = ∑ k ∈ S, coeff p k * signPow k := by
  induction p with
  | nil => simp [evalNeg1, coeff]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    have he : e ∈ S := hS _ List.mem_cons_self
    rw [evalNeg1, ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))]
    simp only [coeff, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq S e, if_pos he]

lemma e1_sum (p : LPoly) (S : Finset Int) (hS : ∀ x ∈ p, x.2 ∈ S) :
    eval1 p = ∑ k ∈ S, coeff p k := by
  induction p with
  | nil => simp [eval1, coeff]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    have he : e ∈ S := hS _ List.mem_cons_self
    rw [eval1, ih (fun y hy => hS y (List.mem_cons_of_mem _ hy))]
    simp only [coeff, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq S e, if_pos he]

lemma en_congr (p q : LPoly) (h : lEq p q) : evalNeg1 p = evalNeg1 q ∧ eval1 p = eval1 q := by
  set S := (p.map Prod.snd).toFinset ∪ (q.map Prod.snd).toFinset
  have hp : ∀ x ∈ p, x.2 ∈ S := fun x hx =>
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hq : ∀ x ∈ q, x.2 ∈ S := fun x hx =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  refine ⟨?_, ?_⟩
  · rw [en_sum p S hp, en_sum q S hq]; exact Finset.sum_congr rfl (fun k _ => by rw [h k])
  · rw [e1_sum p S hp, e1_sum q S hq]; exact Finset.sum_congr rfl (fun k _ => by rw [h k])

lemma sp_pm (k : Int) : signPow k = 1 ∨ signPow k = -1 := by unfold signPow; split_ifs <;> simp

lemma fm_eval (Δ : LPoly) (h : isFoxMilnor Δ) :
    ∃ (f : LPoly) (η ε : Int), (η = 1 ∨ η = -1) ∧ (ε = 1 ∨ ε = -1) ∧
      evalNeg1 Δ = η * (evalNeg1 f * evalNeg1 f) ∧ eval1 Δ = ε * (eval1 f * eval1 f) := by
  obtain ⟨f, k, h | h⟩ := h
  · obtain ⟨h1, h2⟩ := en_congr _ _ h
    rw [en_shift, en_mul, en_inv] at h1
    rw [e1_shift, e1_mul, e1_inv] at h2
    exact ⟨f, signPow k, 1, sp_pm k, Or.inl rfl, h1, by rw [h2]; ring⟩
  · obtain ⟨h1, h2⟩ := en_congr _ _ h
    rw [en_neg, en_shift, en_mul, en_inv] at h1
    rw [e1_neg, e1_shift, e1_mul, e1_inv] at h2
    refine ⟨f, -signPow k, -1, ?_, Or.inr rfl, by rw [h1]; ring, by rw [h2]; ring⟩
    rcases sp_pm k with h | h <;> simp [h]

lemma par (p : LPoly) : (evalNeg1 p - eval1 p) % 2 = 0 := by
  induction p with
  | nil => simp [evalNeg1, eval1]
  | cons x t ih =>
    obtain ⟨c, e⟩ := x
    simp only [evalNeg1, eval1]
    rcases sp_pm e with h | h <;> rw [h] <;> omega

lemma hasPronic_iff (k r : Nat) : hasPronic k r = true ↔ ∃ m ≤ r, m * (m + 1) = k := by
  induction r with
  | zero => simp [hasPronic]
  | succ r ih =>
    simp only [hasPronic, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact ⟨r + 1, le_rfl, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_or_ge m (r + 1) with h' | h'
      · exact Or.inr ⟨m, by omega, h⟩
      · left; have : m = r + 1 := by omega
        subst this; exact h

lemma negPronic_iff (a : Int) : isNegPronic a = true ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  unfold isNegPronic
  split_ifs with ha
  · rw [hasPronic_iff]
    constructor
    · rintro ⟨m, _, hm⟩
      refine ⟨m, ?_⟩
      have : ((m * (m + 1) : Nat) : Int) = ((-a).toNat : Int) := by rw [hm]
      push_cast at this
      rw [Int.toNat_of_nonneg (by omega)] at this
      linarith
    · rintro ⟨m, rfl⟩
      refine ⟨m, ?_, ?_⟩
      · have : (-(-((m : Int) * ((m : Int) + 1)))).toNat = m * (m + 1) := by
          simp only [neg_neg]; exact_mod_cast Int.toNat_natCast (m * (m + 1))
        rw [this]; nlinarith
      · have : (-(-((m : Int) * ((m : Int) + 1)))).toNat = m * (m + 1) := by
          simp only [neg_neg]; exact_mod_cast Int.toNat_natCast (m * (m + 1))
        rw [this]
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m, rfl⟩
    apply ha
    have : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) := by positivity
    linarith

lemma twist_ev (a : Int) : evalNeg1 (twistAlex a) = 1 - 4 * a ∧ eval1 (twistAlex a) = 1 := by
  simp [twistAlex, evalNeg1, eval1, signPow]; constructor <;> ring

lemma sq_ne (s : Int) (h : s * s = 5 ∨ s * s = 11 ∨ s * s = 13) : False := by
  have hb : s * s ≤ 13 := by omega
  have h1 : s ≤ 4 := by nlinarith
  have h2 : -4 ≤ s := by nlinarith
  interval_cases s <;> omega

lemma fm_sq (Δ : LPoly) (h : isFoxMilnor Δ) :
    ∃ s : Int, evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s) := by
  obtain ⟨f, η, ε, hη, _, h1, _⟩ := fm_eval Δ h
  refine ⟨evalNeg1 f, ?_⟩
  rcases hη with rfl | rfl
  · left; rw [h1]; ring
  · right; rw [h1]; ring

lemma twist_fm (a : Int) : isFoxMilnor (twistAlex a) ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1)) := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := fm_sq _ h
    rw [(twist_ev a).1] at hs
    rcases hs with hs | hs
    · have hodd : s % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one s with h0 | h0
        · exfalso
          obtain ⟨j, rfl⟩ : 2 ∣ s := Int.dvd_of_emod_eq_zero h0
          have : 2 * j * (2 * j) = 4 * (j * j) := by ring
          omega
        · exact h0
      obtain ⟨j, hj⟩ : ∃ j, s = 2 * j + 1 := ⟨s / 2, by omega⟩
      subst hj
      have ha : a = -(j * (j + 1)) := by linarith
      rcases le_or_gt 0 j with hj | hj
      · exact ⟨j.toNat, by rw [Int.toNat_of_nonneg hj]; exact ha⟩
      · refine ⟨(-j - 1).toNat, ?_⟩
        rw [Int.toNat_of_nonneg (by omega)]; rw [ha]; ring
    · exfalso
      have : (s * s) % 4 = 3 := by omega
      rcases Int.emod_two_eq_zero_or_one s with h0 | h0
      · obtain ⟨j, rfl⟩ : 2 ∣ s := Int.dvd_of_emod_eq_zero h0
        have : 2 * j * (2 * j) = 4 * (j * j) := by ring
        omega
      · obtain ⟨j, hj⟩ : ∃ j, s = 2 * j + 1 := ⟨s / 2, by omega⟩
        subst hj
        have : (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 := by ring
        omega
  · rintro ⟨m, rfl⟩
    refine ⟨[((m : Int) + 1, 0), (-(m : Int), 1)], 0, Or.inl ?_⟩
    intro k
    simp only [twistAlex, coeff, lShift, lMul, lInv, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.append_nil]
    split_ifs <;> first | omega | ring | (exfalso; omega) | skip

lemma count_sum (P : Int → Bool) : ∀ (len : Nat) (lo : Int),
    countInRange lo len P = ∑ i ∈ Finset.range len, if P (lo + i) then 1 else 0
  | 0, lo => by simp [countInRange]
  | n + 1, lo => by
    rw [countInRange, count_sum P n (lo + 1), Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show lo + 1 + (i : Int) = lo + ((i : Int) + 1) by ring]

lemma count_le (N B : Nat) (h : N < B * (B + 1)) : countFMTwist N ≤ B := by
  unfold countFMTwist
  rw [count_sum, ← Finset.card_filter]
  set lo : Int := -(N : Int)
  have key : ∀ i ∈ (Finset.range (2 * N + 1)).filter (fun i : Nat => isNegPronic (lo + (i : Int)) = true),
      ∃ m : Nat, lo + i = -((m : Int) * ((m : Int) + 1)) ∧ m < B ∧
        Nat.sqrt (-(lo + i)).toNat = m := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range, negPronic_iff] at hi
    obtain ⟨hi, m, hm⟩ := hi
    refine ⟨m, hm, ?_, ?_⟩
    · have h1 : (m : Int) * ((m : Int) + 1) ≤ N := by
        have : (i : Int) ≤ 2 * N := by omega
        linarith
      have h2 : m * (m + 1) ≤ N := by exact_mod_cast h1
      by_contra hc
      push Not at hc
      have : B * (B + 1) ≤ m * (m + 1) := Nat.mul_le_mul hc (by omega)
      omega
    · rw [hm, neg_neg]
      have : ((m : Int) * ((m : Int) + 1)).toNat = m * m + m := by
        rw [show (m : Int) * ((m : Int) + 1) = ((m * m + m : Nat) : Int) by push_cast; ring]
        exact Int.toNat_natCast _
      rw [this]
      exact Nat.sqrt_add_eq m (by omega)
  calc ((Finset.range (2 * N + 1)).filter (fun i : Nat => isNegPronic (lo + (i : Int)) = true)).card
      ≤ (Finset.range B).card := by
        refine Finset.card_le_card_of_injOn (fun i => Nat.sqrt (-(lo + i)).toNat) ?_ ?_
        · intro i hi
          obtain ⟨m, _, hmB, hs⟩ := key i hi
          simp only [Finset.mem_coe, Finset.mem_range]
          rw [hs]; exact hmB
        · intro i hi j hj hij
          obtain ⟨m, hm, _, hs⟩ := key i hi
          obtain ⟨m', hm', _, hs'⟩ := key j hj
          simp only at hij
          rw [hs, hs'] at hij
          subst hij
          have : (lo + i : Int) = lo + j := by rw [hm, hm']
          exact_mod_cast (by linarith : (i : Int) = j)
    _ = B := Finset.card_range B

end OMA.P_mo_187277

open OMA.S_mo_187277 OMA.P_mo_187277 in
/-- Evaluations at ±1 are lEq-invariant and multiplicative, so Fox-Milnor forces Δ(-1) = ±s²; twist classification via 1-4a = s², and a pronic count bound via Nat.sqrt. -/
theorem OMA.solution : type_of% @OMA.S_mo_187277.main := by
  refine ⟨⟨fm_sq, ?_⟩, fun a => ⟨twist_fm a, by rw [negPronic_iff, twist_fm]⟩, ?_, ?_⟩
  · intro Δ h1 h
    obtain ⟨f, η, ε, hη, hε, h2, h3⟩ := fm_eval Δ h
    refine ⟨evalNeg1 f, ?_, ?_⟩
    · rcases hη with rfl | rfl
      · left; rw [h2]; ring
      · right; rw [h2]; ring
    · have hp := par f
      have hodd : (eval1 f) % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one (eval1 f) with h0 | h0
        · exfalso
          obtain ⟨j, hj⟩ : 2 ∣ eval1 f := Int.dvd_of_emod_eq_zero h0
          rw [hj] at h3
          have : 2 * j * (2 * j) = 4 * (j * j) := by ring
          rcases hε with rfl | rfl <;> rcases h1 with h1 | h1 <;> omega
        · exact h0
      have hs : (evalNeg1 f) % 2 = 1 := by omega
      obtain ⟨j, hj⟩ : ∃ j, evalNeg1 f = 2 * j + 1 := ⟨evalNeg1 f / 2, by omega⟩
      rw [hj]
      have : (2 * j + 1) * (2 * j + 1) = 4 * (j * (j + 1)) + 1 := by ring
      rw [this]
      have : (j * (j + 1)) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one j with h0 | h0
        · rw [Int.mul_emod, h0]; simp
        · rw [Int.mul_emod, Int.add_emod, h0]; simp
      omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [twist_fm]; rintro ⟨m, h⟩
      have : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) := by positivity
      linarith
    · rw [twist_fm]; rintro ⟨m, h⟩
      have hm : (m : Int) ≤ 2 := by nlinarith
      have hm' : m ≤ 2 := by exact_mod_cast hm
      interval_cases m <;> norm_num at h
    · intro h
      obtain ⟨s, hs⟩ := fm_sq _ h
      have e : evalNeg1 alex5_1 = 5 := by simp [alex5_1, evalNeg1, signPow]
      rw [e] at hs
      rcases hs with hs | hs
      · exact sq_ne s (Or.inl hs.symm)
      · nlinarith [mul_self_nonneg s]
    · rw [twist_fm]; rintro ⟨m, h⟩
      have : (0 : Int) ≤ (m : Int) * ((m : Int) + 1) := by positivity
      linarith
    · rw [twist_fm]; exact ⟨1, by norm_num⟩
    · intro h
      obtain ⟨s, hs⟩ := fm_sq _ h
      have e : evalNeg1 alex6_2 = -11 := by simp [alex6_2, evalNeg1, signPow]
      rw [e] at hs
      rcases hs with hs | hs
      · nlinarith [mul_self_nonneg s]
      · exact sq_ne s (Or.inr (Or.inl (by linarith)))
    · intro h
      obtain ⟨s, hs⟩ := fm_sq _ h
      have e : evalNeg1 alex6_3 = 13 := by simp [alex6_3, evalNeg1, signPow]
      rw [e] at hs
      rcases hs with hs | hs
      · exact sq_ne s (Or.inr (Or.inr hs.symm))
      · nlinarith [mul_self_nonneg s]
  · refine ⟨count_le, ?_⟩
    intro D hD N hN
    have hB := count_le N (Nat.sqrt N + 1) (by
      have h := Nat.lt_succ_sqrt N
      simp only [Nat.succ_eq_add_one] at h
      nlinarith)
    have hDs : D ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
    have hsN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hs : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    calc D * countFMTwist N ≤ D * (Nat.sqrt N + 1) := Nat.mul_le_mul_left _ hB
      _ < 2 * N + 1 := by nlinarith
