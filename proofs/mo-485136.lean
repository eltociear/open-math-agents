import OMAStatements.S_mo_485136
import Mathlib

namespace OMA.P_mo_485136
open OMA.S_mo_485136

theorem rel_equiv : Equivalence vec2Rel where
  refl u := by unfold vec2Rel; ring
  symm {u v} h := by unfold vec2Rel at *; linear_combination -h
  trans {u v w} h1 h2 := by
    unfold vec2Rel at *
    rcases v.nz with hx | hy
    · exact mul_left_cancel₀ hx (by linear_combination u.x * h2 + w.x * h1)
    · exact mul_left_cancel₀ hy (by linear_combination w.y * h1 + u.y * h2)

theorem mk_eq_iff (u v : Vec2) : mkP1 u = mkP1 v ↔ vec2Rel u v :=
  ⟨fun h => rel_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem act_mk (A : GL2Int) (u : Vec2) : gl2Act A (mkP1 u) = mkP1 (gl2Vec A u) := rfl

def adj (A : GL2Int) : GL2Int :=
  ⟨A.d, -A.b, -A.c, A.a, by intro h; apply A.det_nz; linear_combination h⟩

def gmul (A B : GL2Int) : GL2Int :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d, A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d,
    by
      have : (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
          (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c) =
          (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by ring
      rw [this]; exact mul_ne_zero A.det_nz B.det_nz⟩

theorem act_gmul (A B : GL2Int) (p : P1) : gl2Act (gmul A B) p = gl2Act A (gl2Act B p) := by
  induction p using Quot.ind with
  | mk u =>
    show mkP1 _ = mkP1 _
    rw [mk_eq_iff]; simp only [vec2Rel, gl2Vec, gmul]; ring

theorem adj_act (A : GL2Int) (p : P1) : gl2Act (adj A) (gl2Act A p) = p := by
  induction p using Quot.ind with
  | mk u =>
    show mkP1 _ = mkP1 _
    rw [mk_eq_iff]; simp only [vec2Rel, gl2Vec, adj]; ring

theorem act_adj (A : GL2Int) (p : P1) : gl2Act A (gl2Act (adj A) p) = p := by
  induction p using Quot.ind with
  | mk u =>
    show mkP1 _ = mkP1 _
    rw [mk_eq_iff]; simp only [vec2Rel, gl2Vec, adj]; ring

theorem act_inj (A : GL2Int) : Function.Injective (gl2Act A) := by
  intro p q h
  have := congrArg (gl2Act (adj A)) h
  rwa [adj_act, adj_act] at this

theorem d01 : pZero ≠ pInf := by
  intro h; rw [pZero, pInf, mk_eq_iff] at h; simp [vec2Rel] at h
theorem d02 : pZero ≠ pOne := by
  intro h; rw [pZero, pOne, mk_eq_iff] at h; simp [vec2Rel] at h
theorem d12 : pInf ≠ pOne := by
  intro h; rw [pInf, pOne, mk_eq_iff] at h; simp [vec2Rel] at h

theorem trans3 (p q r : P1) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ A : GL2Int, gl2Act A p = pZero ∧ gl2Act A q = pInf ∧ gl2Act A r = pOne := by
  induction p using Quot.ind with
  | mk p =>
  induction q using Quot.ind with
  | mk q =>
  induction r using Quot.ind with
  | mk r =>
  have hpq' : ¬ vec2Rel p q := fun h => hpq (Quot.sound h)
  have hpr' : ¬ vec2Rel p r := fun h => hpr (Quot.sound h)
  have hqr' : ¬ vec2Rel q r := fun h => hqr (Quot.sound h)
  unfold vec2Rel at hpq' hpr' hqr'
  have h1 : p.x * r.y - p.y * r.x ≠ 0 := by intro h; apply hpr'; linear_combination h
  have h2 : r.x * q.y - r.y * q.x ≠ 0 := by intro h; apply hqr'; linear_combination -h
  have h3 : p.x * q.y - p.y * q.x ≠ 0 := by intro h; apply hpq'; linear_combination h
  refine ⟨⟨(p.x * r.y - p.y * r.x) * q.y, -((p.x * r.y - p.y * r.x) * q.x),
    -((r.x * q.y - r.y * q.x) * p.y), (r.x * q.y - r.y * q.x) * p.x, ?_⟩, ?_, ?_, ?_⟩
  · have : (p.x * r.y - p.y * r.x) * q.y * ((r.x * q.y - r.y * q.x) * p.x) -
        -((p.x * r.y - p.y * r.x) * q.x) * -((r.x * q.y - r.y * q.x) * p.y) =
        (p.x * r.y - p.y * r.x) * (r.x * q.y - r.y * q.x) * (p.x * q.y - p.y * q.x) := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  all_goals
    show mkP1 _ = mkP1 _
    rw [mk_eq_iff]; simp only [vec2Rel, gl2Vec]; ring

theorem stab (A : GL2Int) (h0 : gl2Act A pZero = pZero) (hi : gl2Act A pInf = pInf)
    (h1 : gl2Act A pOne = pOne) (x : P1) : gl2Act A x = x := by
  rw [pZero, act_mk, mk_eq_iff] at h0
  rw [pInf, act_mk, mk_eq_iff] at hi
  rw [pOne, act_mk, mk_eq_iff] at h1
  simp only [vec2Rel, gl2Vec] at h0 hi h1
  induction x using Quot.ind with
  | mk u =>
    show mkP1 _ = mkP1 _
    rw [mk_eq_iff]; simp only [vec2Rel, gl2Vec]
    have hc : A.c = 0 := by linarith
    have hb : A.b = 0 := by linarith
    have had : A.a = A.d := by linarith
    rw [hc, hb, had]; ring

theorem cardBool_compl : ∀ (n : Nat) (S : Fin n → Bool),
    cardBool S + cardBool (fun i => !S i) = n := by
  intro n
  induction n with
  | zero => intro S; rfl
  | succ k ih =>
    intro S
    simp only [cardBool]
    have := ih (fun i => S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hb : S ⟨k, Nat.lt_succ_self k⟩ = true <;> simp [hb] <;> omega

theorem cardBool_false : ∀ (n : Nat), cardBool (fun _ : Fin n => false) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih => simp only [cardBool]; simpa using ih

theorem cardBool_congr {n : Nat} {S T : Fin n → Bool} (h : ∀ i, S i = T i) :
    cardBool S = cardBool T := by
  have : S = T := funext h
  rw [this]

theorem mult_act {n : Nat} (A : GL2Int) (cfg : QuotConfig n) (p : P1) :
    mult (fun i => gl2Act A (cfg i)) (gl2Act A p) = mult cfg p := by
  unfold mult
  apply cardBool_congr
  intro i
  exact decide_eq_decide.2 (act_inj A).eq_iff

theorem mult_act' {n : Nat} (A : GL2Int) (cfg : QuotConfig n) (p : P1) :
    mult (fun i => gl2Act A (cfg i)) p = mult cfg (gl2Act (adj A) p) := by
  conv_lhs => rw [← act_adj A p]
  exact mult_act A cfg _

theorem sss_act {n : Nat} (A : GL2Int) (cfg : QuotConfig n) :
    IsQuotStrictlySemistable (fun i => gl2Act A (cfg i)) ↔ IsQuotStrictlySemistable cfg := by
  unfold IsQuotStrictlySemistable IsQuotSemistable IsQuotStable
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p => ?_, fun h => h2 fun p => ?_⟩
    · have := h1 (gl2Act A p); rwa [mult_act] at this
    · rw [mult_act']; exact h _
  · rintro ⟨h1, h2⟩
    refine ⟨fun p => ?_, fun h => h2 fun p => ?_⟩
    · rw [mult_act']; exact h1 _
    · have := h (gl2Act A p); rwa [mult_act] at this

theorem poly_mult {m : Nat} (cfg : QuotConfig (2 * m)) (S : Fin (2 * m) → Bool)
    (hS : cardBool S = m) (p q : P1) (hpq : p ≠ q) (hc : ∀ i, cfg i = if S i then p else q)
    (x : P1) : mult cfg x ≤ m ∧ mult cfg p = m := by
  have hcomp := cardBool_compl (2 * m) S
  have hp : mult cfg p = m := by
    unfold mult; refine (cardBool_congr ?_).trans hS; intro i
    rw [hc i]; cases h : S i <;> simp [h, Ne.symm hpq]
  refine ⟨?_, hp⟩
  by_cases hx : x = p
  · subst hx; omega
  by_cases hy : x = q
  · subst hy
    have : mult cfg x = cardBool (fun i => !S i) := by
      unfold mult; apply cardBool_congr; intro i
      rw [hc i]; cases h : S i <;> simp [h, hpq]
    omega
  · have : mult cfg x = cardBool (fun _ : Fin (2 * m) => false) := by
      unfold mult; apply cardBool_congr; intro i
      rw [hc i]; cases h : S i <;> simp [h, Ne.symm hx, Ne.symm hy]
    rw [this, cardBool_false]; omega

theorem poly_sss {m : Nat} (hm : 1 ≤ m) (cfg : QuotConfig (2 * m)) (S : Fin (2 * m) → Bool)
    (h : IsPolystableBalanced cfg S) : IsQuotStrictlySemistable cfg := by
  obtain ⟨hS, p, q, hpq, hc⟩ := h
  refine ⟨fun x => ?_, fun hst => ?_⟩
  · have := (poly_mult cfg S hS p q hpq hc x).1; omega
  · have h1 := hst p
    have := (poly_mult cfg S hS p q hpq hc p).2
    omega

theorem third (p q : P1) : ∃ r : P1, p ≠ r ∧ q ≠ r := by
  by_cases h1 : p ≠ pZero ∧ q ≠ pZero
  · exact ⟨_, h1⟩
  by_cases h2 : p ≠ pInf ∧ q ≠ pInf
  · exact ⟨_, h2⟩
  refine ⟨pOne, ?_, ?_⟩
  · intro h; subst h
    have a : q = pZero := by by_contra hq; exact h1 ⟨d02.symm, hq⟩
    have b : q = pInf := by by_contra hq; exact h2 ⟨d12.symm, hq⟩
    exact d01 (a.symm.trans b)
  · intro h; subst h
    have a : p = pZero := by by_contra hq; exact h1 ⟨hq, d02.symm⟩
    have b : p = pInf := by by_contra hq; exact h2 ⟨hq, d12.symm⟩
    exact d01 (a.symm.trans b)

theorem trans2 (p1 q1 p2 q2 : P1) (h1 : p1 ≠ q1) (h2 : p2 ≠ q2) :
    ∃ A : GL2Int, gl2Act A p1 = p2 ∧ gl2Act A q1 = q2 := by
  obtain ⟨r1, a1, b1⟩ := third p1 q1
  obtain ⟨r2, a2, b2⟩ := third p2 q2
  obtain ⟨T1, e1, f1, -⟩ := trans3 p1 q1 r1 h1 a1 b1
  obtain ⟨T2, e2, f2, -⟩ := trans3 p2 q2 r2 h2 a2 b2
  refine ⟨gmul (adj T2) T1, ?_, ?_⟩
  · rw [act_gmul, e1, ← e2, adj_act]
  · rw [act_gmul, f1, ← f2, adj_act]

theorem binom_eq : ∀ n k : Nat, binom n k = Nat.choose n k
  | _, 0 => by simp [binom]
  | 0, _ + 1 => by simp [binom]
  | n + 1, k + 1 => by simp [binom, binom_eq n k, binom_eq n (k + 1), Nat.choose_succ_succ]

theorem aux_eq (m K : Nat) : sssSplitCountAux m K =
    ∑ j ∈ Finset.range (K + 1), if j % 2 = m % 2 then Nat.choose (2 * m) j else 0 := by
  induction K with
  | zero =>
    by_cases h : m % 2 = 0
    · simp [sssSplitCountAux, h, binom_eq]
    · simp [sssSplitCountAux, h, binom_eq, Ne.symm h]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sssSplitCountAux, binom_eq]

theorem parity_sum (n : Nat) (hn : 1 ≤ n) (e : Nat) (he : e < 2) :
    (∑ j ∈ Finset.range (n + 1), if j % 2 = e then Nat.choose n j else 0) = 2 ^ (n - 1) := by
  have hs : ∀ j, ((if j % 2 = 0 then Nat.choose n j else 0 : ℕ) : ℤ) +
      ((if j % 2 = 1 then Nat.choose n j else 0 : ℕ) : ℤ) = (Nat.choose n j : ℤ) := by
    intro j; rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
  have ha : ∀ j, ((if j % 2 = 0 then Nat.choose n j else 0 : ℕ) : ℤ) -
      ((if j % 2 = 1 then Nat.choose n j else 0 : ℕ) : ℤ) = (-1) ^ j * (Nat.choose n j : ℤ) := by
    intro j; rcases Nat.mod_two_eq_zero_or_one j with h | h
    · simp [h, Even.neg_one_pow (Nat.even_iff.2 h)]
    · simp [h, Odd.neg_one_pow (Nat.odd_iff.2 h)]
  have tot : (∑ j ∈ Finset.range (n + 1), ((if j % 2 = 0 then Nat.choose n j else 0 : ℕ) : ℤ)) +
      (∑ j ∈ Finset.range (n + 1), ((if j % 2 = 1 then Nat.choose n j else 0 : ℕ) : ℤ)) =
      2 ^ n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hs j)]
    have := Nat.sum_range_choose n
    exact_mod_cast this
  have alt : (∑ j ∈ Finset.range (n + 1), ((if j % 2 = 0 then Nat.choose n j else 0 : ℕ) : ℤ)) -
      (∑ j ∈ Finset.range (n + 1), ((if j % 2 = 1 then Nat.choose n j else 0 : ℕ) : ℤ)) =
      0 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => ha j),
      Int.alternating_sum_range_choose]
    simp; omega
  have hp : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : ((∑ j ∈ Finset.range (n + 1), if j % 2 = e then Nat.choose n j else 0 : ℕ) : ℤ) =
      2 ^ (n - 1) := by
    rw [Nat.cast_sum]
    interval_cases e <;> linarith
  exact_mod_cast key

theorem split_count (m : Nat) (hm : 1 ≤ m) : sssSplitCount m = 2 ^ (2 * m - 1) := by
  unfold sssSplitCount
  rw [aux_eq]
  exact parity_sum (2 * m) (by omega) (m % 2) (Nat.mod_lt _ (by omega))

end OMA.P_mo_485136

open OMA.P_mo_485136 OMA.S_mo_485136 in
/-- Elementary: parity arithmetic, explicit integer matrices for 3-transitivity on P¹(ℚ),
injectivity of the action, and the even/odd binomial split via the alternating sum. -/
theorem OMA.solution : type_of% @OMA.S_mo_485136.main := by
  refine ⟨fun m => ⟨?_, ?_⟩, fun m hm => ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨⟨d01, d02, d12⟩, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r k h; unfold IsStrictlySemistablePair at h; omega
  · intro cfg h p; have := h p; omega
  · intro r k; unfold IsStrictlySemistablePair; omega
  · intro cfg
    unfold IsQuotStrictlySemistable IsQuotSemistable IsQuotStable
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hc
      push_neg at hc
      exact h2 fun p => by have := h1 p; have := hc p; omega
    · rintro ⟨h1, p, hp⟩
      exact ⟨h1, fun h => by have := h p; omega⟩
  · intro m r k hm h
    unfold IsStrictlySemistablePair at h
    unfold stratumCodim stratumDim homDim
    omega
  · refine ⟨fun i => if decide (i.val < 3) then pZero else pInf, ?_⟩
    exact poly_sss (m := 3) (by omega) _ (fun i => decide (i.val < 3))
      ⟨by decide, pZero, pInf, d01, fun i => rfl⟩
  · decide
  · decide
  · exact trans3
  · exact stab
  · intro n A cfg
    exact ⟨mult_act A cfg, sss_act A cfg⟩
  · intro m S cfg₁ cfg₂ hm h1 h2
    refine ⟨poly_sss hm cfg₁ S h1, ?_⟩
    obtain ⟨hS, p1, q1, hpq1, hc1⟩ := h1
    obtain ⟨-, p2, q2, hpq2, hc2⟩ := h2
    obtain ⟨A, hA1, hA2⟩ := trans2 p1 q1 p2 q2 hpq1 hpq2
    refine ⟨A, fun i => ?_⟩
    rw [hc1 i, hc2 i]
    cases S i <;> simp [hA1, hA2]
  · intro n hn; unfold moduliDim; omega
  · decide
  · intro m hm
    rw [split_count m hm]
    refine ⟨rfl, ?_⟩
    have : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [this, pow_succ]; simp
  · decide
