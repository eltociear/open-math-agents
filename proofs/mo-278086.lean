import OMAStatements.S_mo_278086
import Mathlib

namespace OMA.P_mo_278086
open OMA.S_mo_278086

instance instIndec {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (m : ZMod n × ℕ) :
    Decidable (IsIndec c m) :=
  inferInstanceAs (Decidable (1 ≤ m.2 ∧ m.2 ≤ c m.1))

instance instPdim {n : ℕ} [NeZero n] (c : ZMod n → ℕ) (d : ℕ) (m : ZMod n × ℕ) :
    Decidable (HasPdimAtMost c d m) :=
  inferInstanceAs (Decidable ((syzygyStep c)^[d + 1] (some m) = none))

instance instKup {n : ℕ} [NeZero n] (c : ZMod n → ℕ) : Decidable (IsKupischSeries c) :=
  inferInstanceAs (Decidable (∀ i : ZMod n, 1 ≤ c i ∧ c i ≤ c (i + 1) + 1))

section general
variable {n : ℕ} [NeZero n] (c : ZMod n → ℕ)

theorem kup_drop (hc : IsKupischSeries c) (i : ZMod n) :
    ∀ l : ℕ, c i ≤ c (i + (l : ZMod n)) + l := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    have := (hc (i + (l : ZMod n))).2
    have e : i + ((l + 1 : ℕ) : ZMod n) = i + (l : ZMod n) + 1 := by push_cast; ring
    rw [e]; omega

theorem step_indec (hc : IsKupischSeries c) (m m' : ZMod n × ℕ) (hm : IsIndec c m)
    (h : syzygyStep c (some m) = some m') : IsIndec c m' := by
  obtain ⟨i, l⟩ := m
  simp only [syzygyStep] at h
  split_ifs at h with hl
  cases h
  have := kup_drop c hc i l
  exact ⟨by simp; omega, by simp; omega⟩

theorem iter_none (k : ℕ) : (syzygyStep c)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem iter_indec (hc : IsKupischSeries c) :
    ∀ (j : ℕ) (m m' : ZMod n × ℕ), IsIndec c m → (syzygyStep c)^[j] (some m) = some m' →
      IsIndec c m' := by
  intro j
  induction j with
  | zero => intro m m' hm h; cases h; exact hm
  | succ j ih =>
    intro m m' hm h
    rw [Function.iterate_succ_apply'] at h
    rcases hx : (syzygyStep c)^[j] (some m) with _ | x
    · rw [hx] at h; cases h
    · rw [hx] at h
      exact step_indec c hc x m' (ih m x hm hx) h

theorem omega_add (a b : ℕ) (m : ZMod n × ℕ) :
    InOmegaK c (b + a) m ↔ ∃ m', InOmegaK c a m' ∧ (syzygyStep c)^[b] (some m') = some m := by
  constructor
  · rintro ⟨m0, h0, h⟩
    rw [Function.iterate_add_apply] at h
    rcases hx : (syzygyStep c)^[a] (some m0) with _ | x
    · rw [hx, iter_none] at h; cases h
    · rw [hx] at h
      exact ⟨x, ⟨m0, h0, hx⟩, h⟩
  · rintro ⟨m', ⟨m0, h0, hx⟩, h⟩
    refine ⟨m0, h0, ?_⟩
    rw [Function.iterate_add_apply, hx, h]

theorem g1 (hc : IsKupischSeries c) (k : ℕ) (m : ZMod n × ℕ) :
    InOmegaK c (k + 1) m → InOmegaK c k m := by
  rintro ⟨m0, h0, h⟩
  rw [Function.iterate_succ_apply] at h
  rcases hx : syzygyStep c (some m0) with _ | x
  · rw [hx, iter_none] at h; cases h
  · rw [hx] at h
    exact ⟨x, step_indec c hc m0 x h0 hx, h⟩

theorem g2 (k : ℕ) (hk : ∀ m : ZMod n × ℕ, InOmegaK c (k + 1) m ↔ InOmegaK c k m) :
    ∀ (j : ℕ) (m : ZMod n × ℕ), InOmegaK c (k + j) m ↔ InOmegaK c k m := by
  have step : ∀ j m, InOmegaK c (k + (j + 1)) m ↔ InOmegaK c (k + j) m := by
    intro j m
    rw [show k + (j + 1) = j + (k + 1) by omega, show k + j = j + k by omega, omega_add,
      omega_add]
    simp only [hk]
  intro j
  induction j with
  | zero => intro m; simp
  | succ j ih => intro m; rw [step, ih]

theorem pre_inf (j : ℕ) (m m' : ZMod n × ℕ) (h : (syzygyStep c)^[j] (some m) = some m')
    (hinf : HasInfinitePdim c m') : HasInfinitePdim c m := by
  intro k hk
  apply hinf k
  have e1 := Function.iterate_add_apply (syzygyStep c) k j (some m)
  have e2 := Function.iterate_add_apply (syzygyStep c) j k (some m)
  rw [h] at e1
  rw [hk, iter_none, add_comm] at e2
  rw [← e1, e2]

theorem g3 (m : ZMod n × ℕ) (p : ℕ) (hc : IsKupischSeries c) (hm : IsIndec c m) (hp : 1 ≤ p)
    (h : (syzygyStep c)^[p] (some m) = some m) :
    (∀ k : ℕ, InOmegaK c k m) ∧ HasInfinitePdim c m := by
  have hper : ∀ t, (syzygyStep c)^[p * t] (some m) = some m := by
    intro t
    have : Function.IsPeriodicPt (syzygyStep c) p (some m) := h
    exact this.mul_const t
  have hinf : HasInfinitePdim c m := by
    intro k hk
    have e := Function.iterate_add_apply (syzygyStep c) (p * k - k) k (some m)
    rw [hk, iter_none, show p * k - k + k = p * k by
      have : k ≤ p * k := Nat.le_mul_of_pos_left k hp
      omega, hper] at e
    cases e
  refine ⟨fun k => ?_, hinf⟩
  rcases hx : (syzygyStep c)^[p * k - k] (some m) with _ | x
  · exact absurd hx (hinf _)
  · refine ⟨x, iter_indec c hc _ m x hm hx, ?_⟩
    rw [← hx, ← Function.iterate_add_apply, show k + (p * k - k) = p * k by
      have : k ≤ p * k := Nat.le_mul_of_pos_left k hp
      omega, hper]

theorem g4 (m e₁ e₂ : ZMod n × ℕ) (h1 : IsInjHull c m e₁) (h2 : IsInjHull c m e₂) : e₁ = e₂ := by
  obtain ⟨⟨hi1, hm1⟩, hs1⟩ := h1
  obtain ⟨⟨hi2, hm2⟩, hs2⟩ := h2
  have a := hm1 e₂ hi2 (by rw [hs1, hs2])
  have b := hm2 e₁ hi1 (by rw [hs1, hs2])
  have hl : e₁.2 = e₂.2 := le_antisymm b a
  have hs : socle e₁ = socle e₂ := by rw [hs1, hs2]
  unfold socle at hs
  rw [hl] at hs
  exact Prod.ext (add_right_cancel hs) hl

theorem g5 (m m₁ m₂ : ZMod n × ℕ) (h1 : IsCosyzygy c m m₁) (h2 : IsCosyzygy c m m₂) : m₁ = m₂ := by
  obtain ⟨e1, he1, _, rfl⟩ := h1
  obtain ⟨e2, he2, _, rfl⟩ := h2
  rw [g4 c m e1 e2 he1 he2]

theorem omega_char (k : ℕ) (v : ZMod n × ℕ)
    (h1 : ∀ m0, IsIndec c m0 →
      (syzygyStep c)^[k] (some m0) = none ∨ (syzygyStep c)^[k] (some m0) = some v)
    (h2 : ∃ m0, IsIndec c m0 ∧ (syzygyStep c)^[k] (some m0) = some v) :
    ∀ m, InOmegaK c k m ↔ m = v := by
  intro m
  constructor
  · rintro ⟨m0, hm0, h⟩
    rcases h1 m0 hm0 with h' | h' <;> rw [h'] at h
    · cases h
    · exact (Option.some_inj.mp h).symm
  · rintro rfl; exact h2

end general

theorem indec34_iff (P : ZMod 2 × ℕ → Prop) :
    (∀ m, IsIndec kupisch34 m → P m) ↔
      P (0, 1) ∧ P (0, 2) ∧ P (0, 3) ∧ P (1, 1) ∧ P (1, 2) ∧ P (1, 3) ∧ P (1, 4) := by
  constructor
  · intro h
    exact ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide), h _ (by decide)⟩
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7⟩ ⟨i, l⟩ ⟨h1, h2⟩
    have hi : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    simp only at h1 h2
    rcases hi i with rfl | rfl
    · rw [show kupisch34 0 = 3 by decide] at h2
      interval_cases l <;> assumption
    · rw [show kupisch34 1 = 4 by decide] at h2
      interval_cases l <;> assumption

theorem indec5_iff (P : ZMod 5 × ℕ → Prop) :
    (∀ m, IsIndec kupisch23321 m → P m) ↔
      P (0, 1) ∧ P (0, 2) ∧ P (1, 1) ∧ P (1, 2) ∧ P (1, 3) ∧ P (2, 1) ∧ P (2, 2) ∧ P (2, 3) ∧
        P (3, 1) ∧ P (3, 2) ∧ P (4, 1) := by
  constructor
  · intro h
    exact ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
      h _ (by decide)⟩
  · rintro ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ ⟨i, l⟩ ⟨h1, h2⟩
    have hi : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    simp only at h1 h2
    rcases hi i with rfl | rfl | rfl | rfl | rfl
    · rw [show kupisch23321 0 = 2 by decide] at h2
      interval_cases l <;> assumption
    · rw [show kupisch23321 1 = 3 by decide] at h2
      interval_cases l <;> assumption
    · rw [show kupisch23321 2 = 3 by decide] at h2
      interval_cases l <;> assumption
    · rw [show kupisch23321 3 = 2 by decide] at h2
      interval_cases l <;> assumption
    · rw [show kupisch23321 4 = 1 by decide] at h2
      interval_cases l <;> assumption

def H5 (s : ZMod 5) : ZMod 5 × ℕ :=
  match s.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)
  | 3 => (1, 3)
  | _ => (2, 3)

theorem inj5_iff (e : ZMod 5 × ℕ) :
    IsInjective kupisch23321 e ↔ IsIndec kupisch23321 e ∧
      (let P := fun m : ZMod 5 × ℕ => socle m = socle e → m.2 ≤ e.2
       P (0, 1) ∧ P (0, 2) ∧ P (1, 1) ∧ P (1, 2) ∧ P (1, 3) ∧ P (2, 1) ∧ P (2, 2) ∧ P (2, 3) ∧
        P (3, 1) ∧ P (3, 2) ∧ P (4, 1)) := by
  unfold IsInjective
  rw [indec5_iff (fun m => socle m = socle e → m.2 ≤ e.2)]

theorem H5_hull (m : ZMod 5 × ℕ) : IsInjHull kupisch23321 m (H5 (socle m)) := by
  have key : ∀ s : ZMod 5, IsInjective kupisch23321 (H5 s) ∧ socle (H5 s) = s := by
    intro s
    rw [inj5_iff]
    revert s
    decide +kernel
  exact key (socle m)

theorem hull_eq (m e : ZMod 5 × ℕ) : IsInjHull kupisch23321 m e ↔ e = H5 (socle m) := by
  constructor
  · intro h; exact g4 _ m e _ h (H5_hull m)
  · rintro rfl; exact H5_hull m

def cosF (m : ZMod 5 × ℕ) : Option (ZMod 5 × ℕ) :=
  if m.2 < (H5 (socle m)).2 then some ((H5 (socle m)).1, (H5 (socle m)).2 - m.2) else none

theorem cos_iff (m m' : ZMod 5 × ℕ) : IsCosyzygy kupisch23321 m m' ↔ cosF m = some m' := by
  unfold IsCosyzygy cosF
  simp only [hull_eq]
  constructor
  · rintro ⟨e, rfl, hl, rfl⟩
    rw [if_pos hl]
  · intro h
    split_ifs at h with hl
    cases h
    exact ⟨_, rfl, hl, rfl⟩

theorem cpow_iff : ∀ (j : ℕ) (m m' : ZMod 5 × ℕ),
    IsCosyzygyPow kupisch23321 j m m' ↔ (fun o => Option.bind o cosF)^[j] (some m) = some m' := by
  intro j
  induction j with
  | zero => intro m m'; simp [IsCosyzygyPow, eq_comm]
  | succ j ih =>
    intro m m'
    simp only [IsCosyzygyPow, ih, cos_iff, Function.iterate_succ_apply']
    constructor
    · rintro ⟨mid, h1, h2⟩; rw [h1]; exact h2
    · intro h
      rcases hx : (fun o => Option.bind o cosF)^[j] (some m) with _ | x
      · rw [hx] at h; cases h
      · rw [hx] at h; exact ⟨x, rfl, h⟩

end OMA.P_mo_278086

open OMA.P_mo_278086 OMA.S_mo_278086 in
/-- General iterate lemmas for the syzygy map plus finite enumeration of indecomposables, injective hulls and cosyzygies for the two Kupisch series. -/
theorem OMA.solution : type_of% @OMA.S_mo_278086.main := by
  refine ⟨⟨fun n _ c hc m m' hm h => step_indec c hc m m' hm h, fun n _ c hc k m => g1 c hc k m,
    fun n _ c k hk => g2 c k hk, fun n _ c m p hc hm hp h => g3 c m p hc hm hp h,
    fun n _ c m e1 e2 => g4 c m e1 e2, fun n _ c m m1 m2 => g5 c m m1 m2⟩, ?_, ?_⟩
  · have hk : IsKupischSeries kupisch34 := by decide +kernel
    have inf12 : HasInfinitePdim kupisch34 (1, 2) :=
      (g3 kupisch34 (1, 2) 1 hk (by decide) le_rfl (by decide +kernel)).2
    have k2 : ∀ m, InOmegaK kupisch34 2 m ↔ m = (1, 2) := by
      apply omega_char
      · rw [indec34_iff]; decide +kernel
      · exact ⟨(0, 1), by decide, by decide +kernel⟩
    have k3 : ∀ m, InOmegaK kupisch34 3 m ↔ m = (1, 2) := by
      apply omega_char
      · rw [indec34_iff]; decide +kernel
      · exact ⟨(0, 1), by decide, by decide +kernel⟩
    refine ⟨hk, ?_, ⟨by decide +kernel, by decide +kernel⟩,
      ⟨(0, 2), by decide, by decide +kernel⟩, ?_, ?_⟩
    · rw [indec34_iff]
      refine ⟨Or.inr (pre_inf _ 1 _ _ (by decide +kernel) inf12),
        Or.inr (pre_inf _ 2 _ _ (by decide +kernel) inf12), Or.inl (by decide +kernel),
        Or.inl (by decide +kernel), Or.inr inf12,
        Or.inr (pre_inf _ 2 _ _ (by decide +kernel) inf12), Or.inl (by decide +kernel)⟩
    · rw [k2]; decide
    · intro k hk2 m
      obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
      rw [g2 kupisch34 2 (fun m => by rw [k3, k2]) j m, k2]
  · have pd : ∀ m, IsIndec kupisch23321 m → HasPdimAtMost kupisch23321 3 m := by
      rw [indec5_iff]; decide +kernel
    refine ⟨by decide +kernel, pd, by decide +kernel, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold HasIdimAtMost
      simp only [cpow_iff]
      have key : ∀ i : ZMod 5,
          (fun o => Option.bind o cosF)^[3 + 1] (some (i, kupisch23321 i)) = none := by
        decide +kernel
      rw [key i]; simp
    · intro e he
      exact pd e he.1
    · intro i j hj m e hpow hhull
      obtain rfl : j = 0 := by omega
      simp only [IsCosyzygyPow] at hpow
      subst hpow
      rw [hull_eq] at hhull
      subst hhull
      revert i
      decide +kernel
    · intro h
      have := h 3 1 (by norm_num) (2, 1) (1, 2) ((cpow_iff 1 _ _).2 (by decide +kernel))
        ((hull_eq _ _).2 (by decide +kernel))
      revert this
      decide +kernel
