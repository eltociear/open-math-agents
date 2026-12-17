import OMAStatements.S_mo_165567
import Mathlib

namespace OMA.P_mo_165567
open OMA.S_mo_165567

lemma sumFin_add {r : Nat} (f g : Fin r → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => simp only [sumFin]; rw [ih (fun i => f i.succ) (fun i => g i.succ)]; ring

lemma sumFin_mul {r : Nat} (c : Int) (f : Fin r → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => simp only [sumFin]; rw [ih (fun i => f i.succ)]; ring

lemma sumFin_sq_nonneg {r : Nat} (f : Fin r → Int) : 0 ≤ sumFin (fun i => f i * f i) := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => simp only [sumFin]; have := ih (fun i => f i.succ); nlinarith [mul_self_nonneg (f 0)]

lemma sumFin_sq_zero {r : Nat} (f : Fin r → Int) (h : sumFin (fun i => f i * f i) = 0) :
    ∀ i, f i = 0 := by
  induction r with
  | zero => intro i; exact i.elim0
  | succ r ih =>
    simp only [sumFin] at h
    have h1 := sumFin_sq_nonneg (fun i => f i.succ)
    have h2 := mul_self_nonneg (f ⟨0, Nat.zero_lt_succ _⟩)
    have h0 : f ⟨0, Nat.zero_lt_succ _⟩ * f ⟨0, Nat.zero_lt_succ _⟩ = 0 := by linarith
    have hr : sumFin (fun i => f i.succ * f i.succ) = 0 := by linarith
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact mul_self_eq_zero.mp h0
    · exact ih (fun i => f i.succ) hr j

lemma prod_pos (ms : List Nat) (h : ValidMults ms) : 0 < prodList ms := by
  induction ms with
  | nil => simp [prodList]
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := h
    simp only [prodList]
    have := ih hms
    have : (2 : Int) ≤ m := by exact_mod_cast hm
    positivity

lemma contrib_nonneg (ms : List Nat) (h : ValidMults ms) : 0 ≤ multContrib ms := by
  induction ms with
  | nil => simp [multContrib]
  | cons m ms ih =>
    obtain ⟨hm, hms⟩ := h
    simp only [multContrib]
    have := ih hms
    have := prod_pos ms hms
    have : (2 : Int) ≤ m := by exact_mod_cast hm
    nlinarith

lemma contrib_pos (ms : List Nat) (h : ValidMults ms) (hne : ms ≠ []) : 0 < multContrib ms := by
  rcases ms with _ | ⟨m, ms⟩
  · exact absurd rfl hne
  · obtain ⟨hm, hms⟩ := h
    simp only [multContrib]
    have := contrib_nonneg ms hms
    have := prod_pos ms hms
    have : (2 : Int) ≤ m := by exact_mod_cast hm
    nlinarith

end OMA.P_mo_165567

open OMA.S_mo_165567 OMA.P_mo_165567 in
/-- Lorentzian light-like vectors orthogonal to each other are proportional
(Σ (b fᵢ - a gᵢ)² = 0 via linearity of sumFin); the canonical-degree cases follow from
positivity of ∏ mᵢ and the multiplicity contributions; K3 data are direct computations
(∂²P/∂v² > 0 rules out triple roots). -/
theorem OMA.solution : type_of% @OMA.S_mo_165567.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro r ⟨k, kk⟩ ⟨a, f⟩ ⟨b, g⟩ m n hm hn hK hF0 hF'0 hFF hF'F' hKF'
    simp only [lSmul, Prod.mk.injEq] at hK
    obtain ⟨hk1, hk2⟩ := hK
    simp only [lorentzDot] at hFF hF'F' hKF' ⊢
    have hmn : m * sumFin (fun i => kk i * g i) = n * sumFin (fun i => f i * g i) := by
      rw [← sumFin_mul, ← sumFin_mul]
      congr 1; funext i
      have := congrFun hk2 i
      rw [← mul_assoc, this, mul_assoc]
    have hdot : a * b - sumFin (fun i => f i * g i) = 0 := by
      have : n * (a * b - sumFin (fun i => f i * g i)) = 0 := by
        rw [mul_sub, ← hmn, ← mul_assoc, ← hk1]
        linear_combination m * hKF'
      rcases mul_eq_zero.mp this with h | h
      · omega
      · exact h
    have ha : a ≠ 0 := by
      intro ha0
      apply hF0
      have hs : sumFin (fun i => f i * f i) = 0 := by rw [ha0] at hFF; linarith
      have := sumFin_sq_zero f hs
      simp only [lZero, Prod.mk.injEq]
      exact ⟨ha0, funext this⟩
    have hb : b ≠ 0 := by
      intro hb0
      apply hF'0
      have hs : sumFin (fun i => g i * g i) = 0 := by rw [hb0] at hF'F'; linarith
      have := sumFin_sq_zero g hs
      simp only [lZero, Prod.mk.injEq]
      exact ⟨hb0, funext this⟩
    refine ⟨hdot, ?_, ha, hb, ?_⟩
    · have h1 : m * (k * a) = n * (a * a) := by rw [← mul_assoc, hk1, mul_assoc]
      have h2 : 0 < n * (a * a) := mul_pos hn (mul_self_pos.mpr ha)
      by_contra hc
      push Not at hc
      nlinarith
    · simp only [lSmul, Prod.mk.injEq]
      refine ⟨by ring, ?_⟩
      have hexp : sumFin (fun i => (b * f i - a * g i) * (b * f i - a * g i)) =
          b * b * sumFin (fun i => f i * f i) + (-2 * a * b) * sumFin (fun i => f i * g i) +
            a * a * sumFin (fun i => g i * g i) := by
        rw [show (fun i => (b * f i - a * g i) * (b * f i - a * g i)) = fun i =>
            (b * b * (f i * f i) + (-2 * a * b) * (f i * g i)) + a * a * (g i * g i) from
            funext fun i => by ring, sumFin_add, sumFin_add, sumFin_mul, sumFin_mul, sumFin_mul]
      have hz : sumFin (fun i => (b * f i - a * g i) * (b * f i - a * g i)) = 0 := by
        rw [hexp]
        have e1 : sumFin (fun i => f i * f i) = a * a := by linarith
        have e2 : sumFin (fun i => g i * g i) = b * b := by linarith
        have e3 : sumFin (fun i => f i * g i) = a * b := by linarith
        rw [e1, e2, e3]; ring
      funext i
      have := sumFin_sq_zero (fun i => b * f i - a * g i) hz i
      linarith
  · refine ⟨fun f => ?_, fun f hf => ?_, fun gC chi ms hv hg => ?_, fun chi ms hv => ?_,
      fun chi ms hv hc => ?_, fun ms hv => ?_, fun m₁ m₂ h1 h2 => ?_⟩
    · cases f <;> simp [isSemistable, isAdditive]
    · cases f with
      | I n =>
        simp only [fiberEuler]
        rcases n with _ | n
        · exact absurd rfl hf
        · omega
      | _ => simp [fiberEuler]
    · simp only [kodairaCanonNum]
      have := prod_pos ms hv
      have := contrib_nonneg ms hv
      have : (2 : Int) ≤ gC := by exact_mod_cast hg
      have : (0 : Int) ≤ chi := by positivity
      nlinarith
    · simp only [kodairaCanonNum]
      have hp := prod_pos ms hv
      have hc := contrib_nonneg ms hv
      constructor
      · intro h
        by_contra hn
        push Not at hn
        obtain ⟨h0, rfl⟩ := hn
        have : chi = 0 := by omega
        subst this
        simp [multContrib, prodList] at h
      · rintro (h | h)
        · have : (1 : Int) ≤ chi := by exact_mod_cast h
          push_cast; nlinarith
        · have := contrib_pos ms hv h
          push_cast
          have : (0 : Int) ≤ chi := by positivity
          nlinarith
    · simp only [kodairaCanonNum]
      have := prod_pos ms hv
      have := contrib_nonneg ms hv
      have : (3 : Int) ≤ chi := by exact_mod_cast hc
      push_cast
      nlinarith
    · simp only [kodairaCanonNum]
      constructor
      · intro h hn
        subst hn
        simp [multContrib, prodList] at h
      · intro h
        have := contrib_pos ms hv h
        push_cast
        linarith
    · simp only [kodairaCanonNum, prodList, multContrib]
      have : (2 : Int) ≤ m₁ := by exact_mod_cast h1
      have : (2 : Int) ≤ m₂ := by exact_mod_cast h2
      constructor
      · rintro h ⟨rfl, rfl⟩
        norm_num at h
      · intro h
        have : ¬ ((m₁ : Int) = 2 ∧ (m₂ : Int) = 2) := by
          rintro ⟨e1, e2⟩; exact h ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
        push_cast
        by_cases e1 : (m₁ : Int) = 2
        · have : (3 : Int) ≤ m₂ := by
            by_contra hh; exact this ⟨e1, by omega⟩
          nlinarith
        · have : (3 : Int) ≤ m₁ := by omega
          nlinarith
  · refine ⟨⟨(1, ![1, 0]), (1, ![0, 1]), by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, by simp [isSemistable], by decide, by simp [isAdditive]⟩,
      ⟨?_, ?_, by decide⟩⟩
    · rintro u v ⟨_, _, h⟩
      simp only [k3PolyDvv] at h
      nlinarith [mul_self_nonneg u, mul_self_nonneg v, mul_self_nonneg (u * u),
        mul_nonneg (mul_self_nonneg (u * u)) (mul_self_nonneg v)]
    · intro v; simp only [k3InfFiber, k3InfFiberDv]; ring
