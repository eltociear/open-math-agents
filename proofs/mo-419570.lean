import OMAStatements.S_mo_419570
import Mathlib

namespace OMA.P_mo_419570
open OMA.S_mo_419570

variable {X A B C : Nat → Bool} {e e1 e2 e3 g hh : OracleProg}
  {x y y' z a b c k n p q s t : Nat}

theorem eval_zero_fuel : eval 0 e X x = none := by cases e <;> simp [eval]
theorem evalMu_zero_fuel : evalMu 0 e X x n = none := by simp [evalMu]

theorem st_zero : eval (s+1) .zero X x = some 0 := by simp [eval]
theorem st_succ : eval (s+1) .succ X x = some (x+1) := by simp [eval]
theorem st_id : eval (s+1) .id X x = some x := by simp [eval]
theorem st_pair : eval (s+1) (.pair e1 e2) X x =
    (eval s e1 X x).bind fun a => (eval s e2 X x).map fun b => Nat.pair a b := by
  cases h1 : eval s e1 X x <;> cases h2 : eval s e2 X x <;> simp [eval, h1, h2]
theorem st_fst : eval (s+1) (.fst e) X x = (eval s e X x).map fun p => (Nat.unpair p).1 := by
  cases h : eval s e X x <;> simp [eval, h]
theorem st_snd : eval (s+1) (.snd e) X x = (eval s e X x).map fun p => (Nat.unpair p).2 := by
  cases h : eval s e X x <;> simp [eval, h]
theorem st_cond : eval (s+1) (.cond e1 e2 e3) X x =
    (eval s e1 X x).bind fun c => if c = 0 then eval s e2 X x else eval s e3 X x := by
  cases h : eval s e1 X x with
  | none => simp [eval, h]
  | some c => cases c <;> simp [eval, h]
theorem st_comp : eval (s+1) (.comp e1 e2) X x = (eval s e2 X x).bind fun y => eval s e1 X y := by
  cases h : eval s e2 X x <;> simp [eval, h]
theorem st_query : eval (s+1) (.query e) X x =
    (eval s e X x).map fun q => if X q then 1 else 0 := by
  cases h : eval s e X x <;> simp [eval, h]
theorem st_mu : eval (s+1) (.mu e) X x = evalMu s e X x 0 := by simp [eval]
theorem st_prz : eval (s+1) (.primrec g hh) X (Nat.pair a 0) = eval s g X a := by
  simp [eval, Nat.unpair_pair]
theorem st_prs : eval (s+1) (.primrec g hh) X (Nat.pair a (k+1)) =
    (eval s (.primrec g hh) X (Nat.pair a k)).bind fun r => eval s hh X (Nat.pair a (Nat.pair k r)) := by
  cases h1 : eval s (.primrec g hh) X (Nat.pair a k) <;> simp [eval, Nat.unpair_pair, h1]
theorem st_evalMu : evalMu (s+1) e X x n =
    (eval s e X (Nat.pair x n)).bind fun c => if c = 0 then some n else evalMu s e X x (n+1) := by
  cases h : eval s e X (Nat.pair x n) with
  | none => simp [evalMu, h]
  | some c => cases c <;> simp [evalMu, h]

theorem mono_aux (X : Nat → Bool) : ∀ s : Nat,
    (∀ (e : OracleProg) (x y t : Nat), eval s e X x = some y → s ≤ t → eval t e X x = some y) ∧
    (∀ (e : OracleProg) (x n y t : Nat), evalMu s e X x n = some y → s ≤ t →
      evalMu t e X x n = some y) := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun e x y t h _ => ?_, fun e x n y t h _ => ?_⟩
    · rw [eval_zero_fuel] at h; cases h
    · rw [evalMu_zero_fuel] at h; cases h
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun e x y t h hst => ?_, fun e x n y t h hst => ?_⟩
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hst' : s ≤ t := by omega
      cases e with
      | zero => rw [st_zero] at h ⊢; exact h
      | succ => rw [st_succ] at h ⊢; exact h
      | id => rw [st_id] at h ⊢; exact h
      | pair e1 e2 =>
        rw [st_pair] at h ⊢
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
        obtain ⟨a, h1, b, h2, rfl⟩ := h
        exact ⟨a, ih1 _ _ _ _ h1 hst', b, ih1 _ _ _ _ h2 hst', rfl⟩
      | fst e =>
        rw [st_fst] at h ⊢
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨p, h1, rfl⟩ := h
        exact ⟨p, ih1 _ _ _ _ h1 hst', rfl⟩
      | snd e =>
        rw [st_snd] at h ⊢
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨p, h1, rfl⟩ := h
        exact ⟨p, ih1 _ _ _ _ h1 hst', rfl⟩
      | cond e1 e2 e3 =>
        rw [st_cond] at h ⊢
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨c, h1, h2⟩ := h
        refine ⟨c, ih1 _ _ _ _ h1 hst', ?_⟩
        by_cases hc : c = 0
        · rw [if_pos hc] at h2 ⊢; exact ih1 _ _ _ _ h2 hst'
        · rw [if_neg hc] at h2 ⊢; exact ih1 _ _ _ _ h2 hst'
      | comp e1 e2 =>
        rw [st_comp] at h ⊢
        simp only [Option.bind_eq_some_iff] at h ⊢
        obtain ⟨z, h1, h2⟩ := h
        exact ⟨z, ih1 _ _ _ _ h1 hst', ih1 _ _ _ _ h2 hst'⟩
      | primrec g hh =>
        obtain ⟨a, n, rfl⟩ : ∃ a n, x = Nat.pair a n := ⟨_, _, (Nat.pair_unpair x).symm⟩
        cases n with
        | zero => rw [st_prz] at h ⊢; exact ih1 _ _ _ _ h hst'
        | succ k =>
          rw [st_prs] at h ⊢
          simp only [Option.bind_eq_some_iff] at h ⊢
          obtain ⟨r, h1, h2⟩ := h
          exact ⟨r, ih1 _ _ _ _ h1 hst', ih1 _ _ _ _ h2 hst'⟩
      | query e =>
        rw [st_query] at h ⊢
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨q, h1, rfl⟩ := h
        exact ⟨q, ih1 _ _ _ _ h1 hst', rfl⟩
      | mu e => rw [st_mu] at h ⊢; exact ih2 _ _ _ _ _ h hst'
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hst' : s ≤ t := by omega
      rw [st_evalMu] at h ⊢
      simp only [Option.bind_eq_some_iff] at h ⊢
      obtain ⟨c, h1, h2⟩ := h
      refine ⟨c, ih1 _ _ _ _ h1 hst', ?_⟩
      by_cases hc : c = 0
      · rw [if_pos hc] at h2 ⊢; exact h2
      · rw [if_neg hc] at h2 ⊢; exact ih2 _ _ _ _ _ h2 hst'

theorem mono (h : eval s e X x = some y) (hst : s ≤ t) : eval t e X x = some y :=
  (mono_aux X s).1 e x y t h hst
theorem monoMu (h : evalMu s e X x n = some y) (hst : s ≤ t) : evalMu t e X x n = some y :=
  (mono_aux X s).2 e x n y t h hst

abbrev Ev (e : OracleProg) (X : Nat → Bool) (x y : Nat) : Prop := ∃ s, eval s e X x = some y
abbrev EvMu (e : OracleProg) (X : Nat → Bool) (x n y : Nat) : Prop :=
  ∃ s, evalMu s e X x n = some y

theorem ev_det (h1 : Ev e X x y) (h2 : Ev e X x y') : y = y' := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  have ha := mono h1 (le_max_left s1 s2)
  have hb := mono h2 (le_max_right s1 s2)
  rw [ha] at hb
  exact Option.some.inj hb

theorem ev_zero (X : Nat → Bool) (x : Nat) : Ev .zero X x 0 := ⟨0 + 1, st_zero⟩
theorem ev_succ (X : Nat → Bool) (x : Nat) : Ev .succ X x (x+1) := ⟨0 + 1, st_succ⟩
theorem ev_id (X : Nat → Bool) (x : Nat) : Ev .id X x x := ⟨0 + 1, st_id⟩
theorem ev_pair (h1 : Ev e1 X x a) (h2 : Ev e2 X x b) :
    Ev (.pair e1 e2) X x (Nat.pair a b) := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_pair, mono h1 (le_max_left _ _), mono h2 (le_max_right _ _)]
  rfl
theorem ev_fst (h : Ev e X x p) : Ev (.fst e) X x (Nat.unpair p).1 := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_fst, h]; rfl⟩
theorem ev_snd (h : Ev e X x p) : Ev (.snd e) X x (Nat.unpair p).2 := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_snd, h]; rfl⟩
theorem ev_cond_zero (h1 : Ev e1 X x 0) (h2 : Ev e2 X x y) : Ev (.cond e1 e2 e3) X x y := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_cond, mono h1 (le_max_left _ _)]
  simpa using mono h2 (le_max_right _ _)
theorem ev_cond_ne (h1 : Ev e1 X x c) (hc : c ≠ 0) (h2 : Ev e3 X x y) :
    Ev (.cond e1 e2 e3) X x y := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_cond, mono h1 (le_max_left _ _)]
  simpa [hc] using mono h2 (le_max_right _ _)
theorem ev_comp (h2 : Ev e2 X x z) (h1 : Ev e1 X z y) : Ev (.comp e1 e2) X x y := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_comp, mono h2 (le_max_right _ _)]
  simpa using mono h1 (le_max_left _ _)
theorem ev_query (h : Ev e X x q) : Ev (.query e) X x (if X q then 1 else 0) := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_query, h]; rfl⟩
theorem ev_mu (h : EvMu e X x 0 y) : Ev (.mu e) X x y := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_mu]; exact h⟩
theorem ev_prz (h : Ev g X a y) : Ev (.primrec g hh) X (Nat.pair a 0) y := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_prz]; exact h⟩
theorem ev_prs {r : Nat} (h1 : Ev (.primrec g hh) X (Nat.pair a k) r)
    (h2 : Ev hh X (Nat.pair a (Nat.pair k r)) y) :
    Ev (.primrec g hh) X (Nat.pair a (k+1)) y := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_prs, mono h1 (le_max_left _ _)]
  simpa using mono h2 (le_max_right _ _)
theorem evmu_stop (h : Ev e X (Nat.pair x n) 0) : EvMu e X x n n := by
  obtain ⟨s, h⟩ := h
  exact ⟨s + 1, by rw [st_evalMu, h]; simp⟩
theorem evmu_next (h1 : Ev e X (Nat.pair x n) c) (hc : c ≠ 0) (h2 : EvMu e X x (n+1) y) :
    EvMu e X x n y := by
  obtain ⟨s1, h1⟩ := h1
  obtain ⟨s2, h2⟩ := h2
  refine ⟨max s1 s2 + 1, ?_⟩
  rw [st_evalMu, mono h1 (le_max_left _ _)]
  simpa [hc] using monoMu h2 (le_max_right _ _)

theorem inv_cond (h : Ev (.cond e1 e2 e3) X x y) :
    ∃ c, Ev e1 X x c ∧ ((c = 0 ∧ Ev e2 X x y) ∨ (c ≠ 0 ∧ Ev e3 X x y)) := by
  obtain ⟨s, h⟩ := h
  cases s with
  | zero => rw [eval_zero_fuel] at h; cases h
  | succ s =>
    rw [st_cond] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨c, h1, h2⟩ := h
    refine ⟨c, ⟨s, h1⟩, ?_⟩
    by_cases hc : c = 0
    · left; rw [if_pos hc] at h2; exact ⟨hc, s, h2⟩
    · right; rw [if_neg hc] at h2; exact ⟨hc, s, h2⟩

theorem inv_comp (h : Ev (.comp e1 e2) X x y) : ∃ z, Ev e2 X x z ∧ Ev e1 X z y := by
  obtain ⟨s, h⟩ := h
  cases s with
  | zero => rw [eval_zero_fuel] at h; cases h
  | succ s =>
    rw [st_comp] at h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨z, h1, h2⟩ := h
    exact ⟨z, ⟨s, h1⟩, ⟨s, h2⟩⟩

theorem diverge_aux (X : Nat → Bool) (x : Nat) : ∀ s n, evalMu s .succ X x n = none := by
  intro s
  induction s with
  | zero => intro n; exact evalMu_zero_fuel
  | succ s ih =>
    intro n
    rw [st_evalMu]
    cases s with
    | zero => rw [eval_zero_fuel]; rfl
    | succ s' => rw [st_succ]; simpa using ih (n+1)

theorem no_ev_div : ¬ Ev (.mu .succ) X x y := by
  rintro ⟨s, h⟩
  cases s with
  | zero => rw [eval_zero_fuel] at h; cases h
  | succ s => rw [st_mu, diverge_aux] at h; cases h

/-- Replace every oracle query by a call to the program `r`. -/
def subst (r : OracleProg) : OracleProg → OracleProg
  | .zero => .zero
  | .succ => .succ
  | .id => .id
  | .pair a b => .pair (subst r a) (subst r b)
  | .fst a => .fst (subst r a)
  | .snd a => .snd (subst r a)
  | .cond a b c => .cond (subst r a) (subst r b) (subst r c)
  | .comp a b => .comp (subst r a) (subst r b)
  | .primrec a b => .primrec (subst r a) (subst r b)
  | .query a => .comp r (subst r a)
  | .mu a => .mu (subst r a)

theorem subst_fwd (r : OracleProg) (A B : Nat → Bool)
    (H : ∀ q, Ev r A q (if B q then 1 else 0)) : ∀ s : Nat,
    (∀ (e : OracleProg) (x y : Nat), eval s e B x = some y → Ev (subst r e) A x y) ∧
    (∀ (e : OracleProg) (x n y : Nat), evalMu s e B x n = some y →
      EvMu (subst r e) A x n y) := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun e x y h => ?_, fun e x n y h => ?_⟩
    · rw [eval_zero_fuel] at h; cases h
    · rw [evalMu_zero_fuel] at h; cases h
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun e x y h => ?_, fun e x n y h => ?_⟩
    · cases e with
      | zero =>
        rw [st_zero] at h; injection h with h; subst h
        exact ev_zero A x
      | succ =>
        rw [st_succ] at h; injection h with h; subst h
        exact ev_succ A x
      | id =>
        rw [st_id] at h; injection h with h; subst h
        exact ev_id A x
      | pair e1 e2 =>
        rw [st_pair] at h
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, h1, b, h2, rfl⟩ := h
        exact ev_pair (ih1 _ _ _ h1) (ih1 _ _ _ h2)
      | fst e =>
        rw [st_fst] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨p, h1, rfl⟩ := h
        exact ev_fst (ih1 _ _ _ h1)
      | snd e =>
        rw [st_snd] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨p, h1, rfl⟩ := h
        exact ev_snd (ih1 _ _ _ h1)
      | cond e1 e2 e3 =>
        rw [st_cond] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨c, h1, h2⟩ := h
        by_cases hc : c = 0
        · subst hc; rw [if_pos rfl] at h2
          exact ev_cond_zero (ih1 _ _ _ h1) (ih1 _ _ _ h2)
        · rw [if_neg hc] at h2
          exact ev_cond_ne (ih1 _ _ _ h1) hc (ih1 _ _ _ h2)
      | comp e1 e2 =>
        rw [st_comp] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨z, h1, h2⟩ := h
        exact ev_comp (ih1 _ _ _ h1) (ih1 _ _ _ h2)
      | primrec g hh =>
        obtain ⟨a, n, rfl⟩ : ∃ a n, x = Nat.pair a n := ⟨_, _, (Nat.pair_unpair x).symm⟩
        cases n with
        | zero =>
          rw [st_prz] at h
          exact ev_prz (ih1 _ _ _ h)
        | succ k =>
          rw [st_prs] at h
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨v, h1, h2⟩ := h
          exact ev_prs (ih1 (.primrec g hh) _ _ h1) (ih1 _ _ _ h2)
      | query e =>
        rw [st_query] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨q, h1, rfl⟩ := h
        exact ev_comp (ih1 _ _ _ h1) (H q)
      | mu e =>
        rw [st_mu] at h
        exact ev_mu (ih2 _ _ _ _ h)
    · rw [st_evalMu] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨c, h1, h2⟩ := h
      by_cases hc : c = 0
      · subst hc; rw [if_pos rfl] at h2; injection h2 with h2; subst h2
        exact evmu_stop (ih1 _ _ _ h1)
      · rw [if_neg hc] at h2
        exact evmu_next (ih1 _ _ _ h1) hc (ih2 _ _ _ _ h2)

theorem subst_rev (r : OracleProg) (A B : Nat → Bool)
    (H : ∀ q, Ev r A q (if B q then 1 else 0)) : ∀ s : Nat,
    (∀ (e : OracleProg) (x y : Nat), eval s (subst r e) A x = some y → Ev e B x y) ∧
    (∀ (e : OracleProg) (x n y : Nat), evalMu s (subst r e) A x n = some y →
      EvMu e B x n y) := by
  intro s
  induction s with
  | zero =>
    refine ⟨fun e x y h => ?_, fun e x n y h => ?_⟩
    · rw [eval_zero_fuel] at h; cases h
    · rw [evalMu_zero_fuel] at h; cases h
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun e x y h => ?_, fun e x n y h => ?_⟩
    · cases e with
      | zero =>
        simp only [subst] at h
        rw [st_zero] at h; injection h with h; subst h
        exact ev_zero B x
      | succ =>
        simp only [subst] at h
        rw [st_succ] at h; injection h with h; subst h
        exact ev_succ B x
      | id =>
        simp only [subst] at h
        rw [st_id] at h; injection h with h; subst h
        exact ev_id B x
      | pair e1 e2 =>
        simp only [subst] at h
        rw [st_pair] at h
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, h1, b, h2, rfl⟩ := h
        exact ev_pair (ih1 _ _ _ h1) (ih1 _ _ _ h2)
      | fst e =>
        simp only [subst] at h
        rw [st_fst] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨p, h1, rfl⟩ := h
        exact ev_fst (ih1 _ _ _ h1)
      | snd e =>
        simp only [subst] at h
        rw [st_snd] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨p, h1, rfl⟩ := h
        exact ev_snd (ih1 _ _ _ h1)
      | cond e1 e2 e3 =>
        simp only [subst] at h
        rw [st_cond] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨c, h1, h2⟩ := h
        by_cases hc : c = 0
        · subst hc; rw [if_pos rfl] at h2
          exact ev_cond_zero (ih1 _ _ _ h1) (ih1 _ _ _ h2)
        · rw [if_neg hc] at h2
          exact ev_cond_ne (ih1 _ _ _ h1) hc (ih1 _ _ _ h2)
      | comp e1 e2 =>
        simp only [subst] at h
        rw [st_comp] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨z, h1, h2⟩ := h
        exact ev_comp (ih1 _ _ _ h1) (ih1 _ _ _ h2)
      | primrec g hh =>
        simp only [subst] at h
        obtain ⟨a, n, rfl⟩ : ∃ a n, x = Nat.pair a n := ⟨_, _, (Nat.pair_unpair x).symm⟩
        cases n with
        | zero =>
          rw [st_prz] at h
          exact ev_prz (ih1 _ _ _ h)
        | succ k =>
          rw [st_prs] at h
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨v, h1, h2⟩ := h
          exact ev_prs (ih1 (.primrec g hh) _ _ h1) (ih1 _ _ _ h2)
      | query e =>
        simp only [subst] at h
        rw [st_comp] at h
        simp only [Option.bind_eq_some_iff] at h
        obtain ⟨q, h1, h2⟩ := h
        have hy : y = if B q then 1 else 0 := ev_det ⟨s, h2⟩ (H q)
        subst hy
        exact ev_query (ih1 _ _ _ h1)
      | mu e =>
        simp only [subst] at h
        rw [st_mu] at h
        exact ev_mu (ih2 _ _ _ _ h)
    · rw [st_evalMu] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨c, h1, h2⟩ := h
      by_cases hc : c = 0
      · subst hc; rw [if_pos rfl] at h2; injection h2 with h2; subst h2
        exact evmu_stop (ih1 _ _ _ h1)
      · rw [if_neg hc] at h2
        exact evmu_next (ih1 _ _ _ h1) hc (ih2 _ _ _ _ h2)

theorem tr_refl (A : Nat → Bool) : TuringRed A A :=
  ⟨.query .id, fun x => ev_query (ev_id A x)⟩

theorem tr_trans (h1 : TuringRed C B) (h2 : TuringRed B A) : TuringRed C A := by
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  refine ⟨subst e2 e1, fun x => ?_⟩
  obtain ⟨s, hs⟩ := h1 x
  exact (subst_fwd e2 A B h2 s).1 e1 x _ hs

theorem tr_empty (X : Nat → Bool) : TuringRed (fun _ => false) X :=
  ⟨.zero, fun x => ⟨0 + 1, by rw [st_zero]; simp⟩⟩

theorem cein_subst {D Z : Nat → Bool} (hCE : CEIn D X) (hX : TuringRed X Z) : CEIn D Z := by
  obtain ⟨e, he⟩ := hCE
  obtain ⟨r, hr⟩ := hX
  refine ⟨subst r e, fun x => ?_⟩
  rw [he x]
  constructor
  · rintro ⟨s, y, hs⟩
    obtain ⟨t, ht⟩ := (subst_fwd r Z X hr s).1 e x y hs
    exact ⟨t, y, ht⟩
  · rintro ⟨s, y, hs⟩
    obtain ⟨t, ht⟩ := (subst_rev r Z X hr s).1 e x y hs
    exact ⟨t, y, ht⟩

/-- Join of two sets, tagged by the first component of the unpairing. -/
def join (B C : Nat → Bool) : Nat → Bool :=
  fun x => if (Nat.unpair x).1 = 0 then B (Nat.unpair x).2 else C (Nat.unpair x).2

theorem join_red (hB : TuringRed B A) (hC : TuringRed C A) : TuringRed (join B C) A := by
  obtain ⟨eB, hB⟩ := hB
  obtain ⟨eC, hC⟩ := hC
  refine ⟨.cond (.fst .id) (.comp eB (.snd .id)) (.comp eC (.snd .id)), fun x => ?_⟩
  have h1 : Ev (.fst .id) A x (Nat.unpair x).1 := ev_fst (ev_id A x)
  have h2 : Ev (.snd .id) A x (Nat.unpair x).2 := ev_snd (ev_id A x)
  by_cases hc : (Nat.unpair x).1 = 0
  · have hj : join B C x = B (Nat.unpair x).2 := by simp [join, hc]
    rw [hj]; rw [hc] at h1
    exact ev_cond_zero h1 (ev_comp h2 (hB _))
  · have hj : join B C x = C (Nat.unpair x).2 := by simp [join, hc]
    rw [hj]
    exact ev_cond_ne h1 hc (ev_comp h2 (hC _))

theorem red_join_left : TuringRed B (join B C) :=
  ⟨.query (.pair .zero .id), fun x => by
    have h := ev_query (ev_pair (ev_zero (join B C) x) (ev_id (join B C) x))
    have he : join B C (Nat.pair 0 x) = B x := by simp [join, Nat.unpair_pair]
    rw [he] at h
    exact h⟩

theorem red_join_right : TuringRed C (join B C) :=
  ⟨.query (.pair (.comp .succ .zero) .id), fun x => by
    have h := ev_query (ev_pair (ev_comp (ev_zero (join B C) x) (ev_succ (join B C) 0))
      (ev_id (join B C) x))
    have he : join B C (Nat.pair (0 + 1) x) = C x := by simp [join, Nat.unpair_pair]
    rw [he] at h
    exact h⟩

theorem cein_join (hCE : CEIn C B) : CEIn (join B C) B := by
  obtain ⟨e, he⟩ := hCE
  refine ⟨.cond (.fst .id) (.cond (.query (.snd .id)) (.mu .succ) .zero) (.comp e (.snd .id)),
    fun x => ?_⟩
  have h1 : Ev (.fst .id) B x (Nat.unpair x).1 := ev_fst (ev_id B x)
  have h2 : Ev (.snd .id) B x (Nat.unpair x).2 := ev_snd (ev_id B x)
  have hq : Ev (.query (.snd .id)) B x (if B (Nat.unpair x).2 then 1 else 0) := ev_query h2
  by_cases hc : (Nat.unpair x).1 = 0
  · have hj : join B C x = B (Nat.unpair x).2 := by simp [join, hc]
    rw [hj]
    constructor
    · intro hb
      rw [hb] at hq
      have hq1 : Ev (.query (.snd .id)) B x 1 := by simpa using hq
      have h1' := h1
      rw [hc] at h1'
      have hP : Ev (.cond (.fst .id) (.cond (.query (.snd .id)) (.mu .succ) .zero)
          (.comp e (.snd .id))) B x 0 :=
        ev_cond_zero h1' (ev_cond_ne hq1 one_ne_zero (ev_zero B x))
      obtain ⟨t, ht⟩ := hP
      exact ⟨t, 0, ht⟩
    · rintro ⟨s, y, hs⟩
      obtain ⟨c, hc1, hcase⟩ := inv_cond ⟨s, hs⟩
      have hcc : c = (Nat.unpair x).1 := ev_det hc1 h1
      rcases hcase with ⟨_, h3⟩ | ⟨hne, _⟩
      · obtain ⟨c', hq', hcase'⟩ := inv_cond h3
        have hc' := ev_det hq' hq
        rcases hcase' with ⟨_, hdiv⟩ | ⟨hne', _⟩
        · exact absurd hdiv no_ev_div
        · by_contra hb
          apply hne'
          rw [hc']
          simp [hb]
      · exact absurd (hcc.trans hc) hne
  · have hj : join B C x = C (Nat.unpair x).2 := by simp [join, hc]
    rw [hj, he]
    constructor
    · rintro ⟨s, y, hs⟩
      have hP : Ev (.cond (.fst .id) (.cond (.query (.snd .id)) (.mu .succ) .zero)
          (.comp e (.snd .id))) B x y :=
        ev_cond_ne h1 hc (ev_comp h2 ⟨s, hs⟩)
      obtain ⟨t, ht⟩ := hP
      exact ⟨t, y, ht⟩
    · rintro ⟨s, y, hs⟩
      obtain ⟨c, hc1, hcase⟩ := inv_cond ⟨s, hs⟩
      have hcc : c = (Nat.unpair x).1 := ev_det hc1 h1
      rcases hcase with ⟨h0, _⟩ | ⟨_, h3⟩
      · exact absurd (hcc.symm.trans h0) hc
      · obtain ⟨z, hz, hez⟩ := inv_comp h3
        have hzz : z = (Nat.unpair x).2 := ev_det hz h2
        subst hzz
        obtain ⟨t, ht⟩ := hez
        exact ⟨t, y, ht⟩

theorem final : type_of% @OMA.S_mo_419570.main := by
  refine ⟨fun A => tr_refl A, fun A B C h1 h2 => tr_trans h1 h2, fun A => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro hA B C hB hC hCE
    by_contra hn
    exact hA (join B C) (join_red hB hC)
      ⟨B, red_join_left, fun h => hn (tr_trans red_join_right h), cein_join hCE⟩
  · rintro h D hD ⟨X, hX, hnD, hCE⟩
    exact hnD (h X D (tr_trans hX hD) hD hCE)
  · intro A D hA hD D' hD'
    exact hA D' (tr_trans hD' hD)
  · rintro A hA D hD ⟨X, hX, hnD, hCE⟩
    exact hnD (tr_trans (tr_trans hD hA) (tr_empty X))
  · intro A E hE hne hCE hA
    exact hA E hE ⟨fun _ => false, tr_empty E, hne, hCE⟩
  · rintro A ⟨hA0, hmin⟩ hnce D hD ⟨X, hX, hnD, hCE⟩
    rcases hmin X (tr_trans hX hD) with hX0 | hAX
    · rcases hmin D hD with hD0 | hAD
      · exact hnD (tr_trans hD0 (tr_empty X))
      · exact hnce ⟨D, hAD, hD, cein_subst hCE hX0⟩
    · exact hnD (tr_trans hD hAX)

end OMA.P_mo_419570

/-- Oracle substitution (both directions, via fuel monotonicity and determinism) gives transitivity
and relativisation of c.e.-ness; a tagged join `B ⊕ C` handles the equivalence. -/
theorem OMA.solution : type_of% @OMA.S_mo_419570.main := OMA.P_mo_419570.final
