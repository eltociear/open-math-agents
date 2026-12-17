import OMAStatements.S_mo_464184
import Mathlib

namespace OMA.P_mo_464184
open OMA.S_mo_464184

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by rw [sumFin, sumFin_eq, Fin.sum_univ_castSucc]

theorem countHit_eq : ∀ {n : Nat} (hit : Fin n → Bool),
    (countHit hit : Int) = ∑ i, (if hit i then (1 : Int) else 0)
  | 0, hit => by simp [countHit]
  | n + 1, hit => by
      rw [countHit, Nat.cast_add, countHit_eq, Fin.sum_univ_castSucc]
      split <;> simp_all

theorem S_sub : ∀ (n : Nat) (M N : Fin n → Fin n → Int),
    sumStrictPairs (fun i j => M i j - N i j) = sumStrictPairs M - sumStrictPairs N
  | 0, _, _ => by simp [sumStrictPairs]
  | n + 1, M, N => by
      have ih := S_sub n (fun i j => M i.castSucc j.castSucc) (fun i j => N i.castSucc j.castSucc)
      simp only [sumStrictPairs, sumFin_eq] at ih ⊢
      rw [ih, Finset.sum_sub_distrib]
      ring

theorem S_zero : ∀ (n : Nat) (M : Fin n → Fin n → Int), (∀ i j, M i j = 0) →
    sumStrictPairs M = 0
  | 0, _, _ => by simp [sumStrictPairs]
  | n + 1, M, h => by
      have ih := S_zero n (fun i j => M i.castSucc j.castSucc) (fun i j => h _ _)
      simp only [sumStrictPairs, sumFin_eq] at ih ⊢
      rw [ih]
      simp [h]

def Tm {n : Nat} (hit : Fin n → Bool) (i j : Fin n) : Int :=
  if i = j then 0 else if hit i && hit j then 1 else 0

theorem S_T : ∀ (n : Nat) (hit : Fin n → Bool),
    2 * sumStrictPairs (Tm hit) = (countHit hit : Int) * ((countHit hit : Int) - 1)
  | 0, hit => by simp [sumStrictPairs, countHit]
  | n + 1, hit => by
      have ih := S_T n (fun i => hit i.castSucc)
      have e1 : (fun i j : Fin n => Tm hit i.castSucc j.castSucc) = Tm (fun i => hit i.castSucc) := by
        funext i j
        simp [Tm, Fin.castSucc_inj]
      have e2 : sumFin (fun i : Fin n => Tm hit i.castSucc (Fin.last n)) =
          if hit (Fin.last n) then (countHit (fun i => hit i.castSucc) : Int) else 0 := by
        rw [sumFin_eq, countHit_eq]
        split
        · next h =>
          apply Finset.sum_congr rfl
          intro i _
          simp [Tm, Fin.castSucc_ne_last, h]
        · next h =>
          apply Finset.sum_eq_zero
          intro i _
          simp [Tm, Fin.castSucc_ne_last, h]
      simp only [sumStrictPairs]
      rw [e1, e2, countHit, Nat.cast_add]
      split <;> simp_all <;> linear_combination ih

theorem countHit_true : ∀ (n : Nat), countHit (fun _ : Fin n => true) = n
  | 0 => rfl
  | n + 1 => by rw [countHit, countHit_true n]; simp

theorem sumFin_euler (X : SncLogSurface) :
    sumFin (compEuler2gMinus2 X) = sumFin X.kDot + sumFin X.selfInt := by
  rw [sumFin_eq, sumFin_eq, sumFin_eq, ← Finset.sum_add_distrib]
  rfl

theorem sumFin_const {n : Nat} (c : Int) : sumFin (fun _ : Fin n => c) = n * c := by
  rw [sumFin_eq]; simp

end OMA.P_mo_464184

open OMA.S_mo_464184 OMA.P_mo_464184 in
/-- All sums are rewritten as Finset sums; the strict-pair sum of the hit-indicator matrix is h(h-1)/2 by induction, giving the blow-up laws, and the concrete examples are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_464184.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P ⟨he, hp⟩
    have hS : sumStrictPairs P.pairInt = 0 := S_zero _ _ hp
    have hE : sumFin (compEuler2gMinus2 P) = 0 := by
      rw [sumFin_eq]; exact Finset.sum_eq_zero (fun i _ => he i)
    have hK : kDotD P = - sumFin P.selfInt := by
      unfold kDotD
      rw [sumFin_eq, sumFin_eq, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := he i
      unfold compEuler2gMinus2 at this
      omega
    have h1 : logC2 P = P.c2 := by simp [logC2, hE, hS]
    have h2 : logC1Sq P = P.kSq - sumFin P.selfInt := by
      simp only [logC1Sq, dSq, hK, hS]; ring
    refine ⟨h1, h2, ?_⟩
    unfold logBMYDeficit
    rw [h1, h2]
    omega
  · intro P hit hpair
    set h : Int := (countHit hit : Int) with hh
    have hT := S_T _ hit
    have hk : kDotD (blowUpLog P hit hpair) = kDotD P + h - 1 := by
      unfold kDotD
      show sumFin (n := P.numComp + 1)
        (Fin.lastCases (-1) (fun i => if hit i then P.kDot i + 1 else P.kDot i)) = _
      rw [sumFin, sumFin_eq, sumFin_eq, hh, countHit_eq]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [← Finset.sum_add_distrib]
      have : ∀ i, (if hit i then P.kDot i + 1 else P.kDot i) = P.kDot i + (if hit i then 1 else 0) := by
        intro i; split <;> simp
      simp only [this]
      ring
    have hs : sumFin (blowUpLog P hit hpair).selfInt = sumFin P.selfInt - h - 1 := by
      show sumFin (n := P.numComp + 1)
        (Fin.lastCases (-1) (fun i => if hit i then P.selfInt i - 1 else P.selfInt i)) = _
      rw [sumFin, sumFin_eq, sumFin_eq, hh, countHit_eq]
      simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      have : ∀ i, (if hit i then P.selfInt i - 1 else P.selfInt i) = P.selfInt i - (if hit i then 1 else 0) := by
        intro i; split <;> simp
      simp only [this]
      rw [Finset.sum_sub_distrib]
      ring
    have hp : sumStrictPairs (blowUpLog P hit hpair).pairInt =
        sumStrictPairs P.pairInt - sumStrictPairs (Tm hit) + h := by
      show sumStrictPairs (n := P.numComp + 1) (blowUpLogPairInt P hit) = _
      rw [sumStrictPairs]
      have e1 : (fun i j : Fin P.numComp => blowUpLogPairInt P hit i.castSucc j.castSucc) =
          fun i j => P.pairInt i j - Tm hit i j := by
        funext i j
        unfold blowUpLogPairInt Tm
        simp only [Fin.castSucc_inj, Fin.lastCases_castSucc]
        by_cases hij : i = j
        · subst hij; simp [P.pairInt_diag]
        · simp only [hij, if_false]
          split <;> simp
      have e2 : sumFin (fun i : Fin P.numComp => blowUpLogPairInt P hit i.castSucc (Fin.last _)) = h := by
        rw [sumFin_eq, hh, countHit_eq]
        apply Finset.sum_congr rfl
        intro i _
        unfold blowUpLogPairInt
        simp [Fin.castSucc_ne_last]
      rw [e1, e2, S_sub]
    have hc : sumFin (compEuler2gMinus2 (blowUpLog P hit hpair)) =
        sumFin (compEuler2gMinus2 P) - 2 := by
      rw [sumFin_euler, sumFin_euler, hs]
      have := hk
      unfold kDotD at this
      rw [this]
      ring
    have c1 : logC1Sq (blowUpLog P hit hpair) = logC1Sq P - (h - 2) ^ 2 := by
      unfold logC1Sq dSq
      rw [hk, hs, hp]
      simp only [blowUpLog]
      linear_combination (-1 : Int) * hT
    have c2 : 2 * logC2 (blowUpLog P hit hpair) = 2 * logC2 P - (h - 1) * (h - 2) := by
      unfold logC2
      rw [hc, hp]
      simp only [blowUpLog]
      linear_combination (-1 : Int) * hT
    refine ⟨c1, c2, fun hle => ?_⟩
    have hd : 2 * logBMYDeficit (blowUpLog P hit hpair) =
        2 * logBMYDeficit P - 3 * ((h - 1) * (h - 2)) + 2 * (h - 2) ^ 2 := by
      unfold logBMYDeficit
      linear_combination 3 * c2 - 2 * c1
    have h0 : 0 ≤ h := by rw [hh]; positivity
    have h2 : h ≤ 2 := by rw [hh]; exact_mod_cast hle
    have hcases : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    constructor
    · rcases hcases with e | e | e <;> rw [e] at hd <;> linarith
    · constructor
      · intro heq
        rcases hcases with e | e | e
        · rw [e] at hd; linarith
        · rw [e] at hd; linarith
        · rw [hh] at e; exact_mod_cast e
      · intro e
        have : h = 2 := by rw [hh, e]; rfl
        rw [this] at hd; linarith
  · intro d
    have hT := S_T d (fun _ => true)
    rw [countHit_true] at hT
    have hpe : (p2Lines d).pairInt = Tm (fun _ : Fin d => true) := by
      funext i j; simp [p2Lines, Tm]
    have hS : sumStrictPairs (p2Lines d).pairInt = sumStrictPairs (Tm (fun _ : Fin d => true)) := by
      rw [hpe]
      try rfl
    have hk : kDotD (p2Lines d) = d * (-3) := sumFin_const (-3)
    have hs : sumFin (p2Lines d).selfInt = d * 1 := sumFin_const 1
    have hc : sumFin (compEuler2gMinus2 (p2Lines d)) = d * (-2) := by
      have : compEuler2gMinus2 (p2Lines d) = fun _ => -2 := by
        funext i; simp [compEuler2gMinus2, p2Lines]
      rw [this]; exact sumFin_const (-2)
    have c1 : logC1Sq (p2Lines d) = ((d : Int) - 3) ^ 2 := by
      unfold logC1Sq dSq
      rw [hk, hs, hS]
      simp only [p2Lines]
      linear_combination hT
    have c2 : 2 * logC2 (p2Lines d) = ((d : Int) - 2) * ((d : Int) - 3) := by
      unfold logC2
      rw [hc, hS]
      simp only [p2Lines]
      linear_combination hT
    have hd : 2 * logBMYDeficit (p2Lines d) = (d : Int) * ((d : Int) - 3) := by
      unfold logBMYDeficit
      linear_combination 3 * c2 - 2 * c1
    refine ⟨c1, c2, hd, fun h3 => ?_⟩
    have h3' : (3 : Int) ≤ d := by exact_mod_cast h3
    constructor
    · nlinarith
    · constructor
      · intro h0
        rw [h0] at hd
        have : (d : Int) = 3 := by nlinarith
        exact_mod_cast this
      · intro e
        subst e
        norm_num at hd
        linarith
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold isEllipticCuspCompactification
      constructor <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro m hm
      have hk : kDotD (hirzebruchHolzapfelCover m) = ((4 * m : Nat) : Int) * 1 := sumFin_const 1
      have hs : sumFin (hirzebruchHolzapfelCover m).selfInt = ((4 * m : Nat) : Int) * (-1) :=
        sumFin_const (-1)
      have hS : sumStrictPairs (hirzebruchHolzapfelCover m).pairInt = 0 :=
        S_zero _ _ (fun _ _ => rfl)
      have hc : sumFin (compEuler2gMinus2 (hirzebruchHolzapfelCover m)) = 0 := by
        rw [sumFin_eq]; exact Finset.sum_eq_zero (fun i _ => by simp [compEuler2gMinus2, hirzebruchHolzapfelCover])
      have c1 : logC1Sq (hirzebruchHolzapfelCover m) = 3 * (m : Int) := by
        unfold logC1Sq dSq; rw [hk, hs, hS]; simp only [hirzebruchHolzapfelCover]; push_cast; ring
      have c2 : logC2 (hirzebruchHolzapfelCover m) = (m : Int) := by
        unfold logC2; rw [hc, hS]; simp [hirzebruchHolzapfelCover]
      refine ⟨⟨fun i => by simp [compEuler2gMinus2, hirzebruchHolzapfelCover], fun _ _ => rfl⟩,
        c1, c2, ?_, ?_⟩
      · rw [c1]; have : (1 : Int) ≤ m := by exact_mod_cast hm
        omega
      · unfold logBMYDeficit; rw [c1, c2]; ring
  · refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
