import OMAStatements.S_mo_103761
import Mathlib

namespace OMA.P_mo_103761

open OMA.S_mo_103761

/-! ### fast-growing hierarchy -/

lemma iter_zero_fgh (k m : Nat) : iterFn (fgh .zero) k m = m + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show fgh .zero (iterFn (fgh .zero) k m) = m + (k + 1)
    rw [ih]
    rfl

lemma h2 (n : Nat) : fgh (ordNat 1) n = 2 * n := by
  show iterFn (fgh .zero) n n = 2 * n
  rw [iter_zero_fgh]
  omega

lemma iter1 (k m : Nat) : iterFn (fgh (ordNat 1)) k m = 2 ^ k * m := by
  induction k with
  | zero =>
    show m = 2 ^ 0 * m
    omega
  | succ k ih =>
    show fgh (ordNat 1) (iterFn (fgh (ordNat 1)) k m) = 2 ^ (k + 1) * m
    rw [h2, ih]
    ring

lemma h3 (n : Nat) : fgh (ordNat 2) n = 2 ^ n * n := iter1 n n

lemma iter_ge (f : Nat → Nat) (hf : ∀ m, 1 ≤ m → m < f m) :
    ∀ k m, 1 ≤ m → m ≤ iterFn f k m := by
  intro k
  induction k with
  | zero =>
    intro m _
    exact le_refl m
  | succ k ih =>
    intro m hm
    have h1 := ih m hm
    have h2 := hf (iterFn f k m) (le_trans hm h1)
    show m ≤ f (iterFn f k m)
    omega

lemma iter_comm (f : Nat → Nat) : ∀ k x, iterFn f (k + 1) x = iterFn f k (f x) := by
  intro k
  induction k with
  | zero =>
    intro x
    rfl
  | succ k ih =>
    intro x
    show f (iterFn f (k + 1) x) = f (iterFn f k (f x))
    rw [ih]

lemma fgh_gt : ∀ (α : TreeOrd) (n : Nat), 1 ≤ n → n < fgh α n := by
  intro α
  induction α with
  | zero =>
    intro n _
    exact Nat.lt_succ_self n
  | succ a ih =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := iter_ge (fgh a) ih k (k + 1) hn
    have h2 := ih _ (le_trans hn h1)
    show k + 1 < fgh a (iterFn (fgh a) k (k + 1))
    omega
  | lim g ih =>
    intro n hn
    exact ih n n hn

lemma fgh_le_succ (α : TreeOrd) (n : Nat) (hn : 1 ≤ n) : fgh α n ≤ fgh (.succ α) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h := fgh_gt α (k + 1) hn
  have e := iter_comm (fgh α) k (k + 1)
  show fgh α (k + 1) ≤ iterFn (fgh α) (k + 1) (k + 1)
  rw [e]
  exact iter_ge _ (fgh_gt α) k _ (by omega)

lemma fgh_lt_succ (α : TreeOrd) (n : Nat) (hn : 2 ≤ n) : fgh α n < fgh (.succ α) n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h := fgh_gt α (k + 2) (by omega)
  have e := iter_comm (fgh α) (k + 1) (k + 2)
  show fgh α (k + 2) < iterFn (fgh α) (k + 1 + 1) (k + 2)
  rw [e]
  have h1 := iter_ge (fgh α) (fgh_gt α) k (fgh α (k + 2)) (by omega)
  have h2 := fgh_gt α (iterFn (fgh α) k (fgh α (k + 2))) (by omega)
  show fgh α (k + 2) < fgh α (iterFn (fgh α) k (fgh α (k + 2)))
  omega

lemma p1 : part1_fgh_growth := by
  unfold part1_fgh_growth
  exact ⟨fun n => rfl, h2, h3, fun n => rfl, fgh_gt, fgh_le_succ, fgh_lt_succ,
    fun n hn => ⟨fgh_gt _ n hn, fgh_gt _ n hn⟩⟩

/-! ### tapes -/

lemma listOnes_cons (c : Bool) (r : List Bool) :
    listOnes (c :: r) = (if c then 1 else 0) + listOnes r := by
  cases c
  · show listOnes r = 0 + listOnes r
    omega
  · show listOnes r + 1 = 1 + listOnes r
    omega

lemma listOnes_replicate (k : Nat) : listOnes (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show listOnes (List.replicate k true) + 1 = k + 1
    rw [ih]

lemma moveLeft_ones (t : Tape) : tapeOnes (moveLeft t) = tapeOnes t := by
  obtain ⟨l, c, r⟩ := t
  cases l with
  | nil =>
    show 0 + 0 + listOnes (c :: r) = 0 + (if c then 1 else 0) + listOnes r
    rw [listOnes_cons]
    omega
  | cons b bs =>
    show listOnes bs + (if b then 1 else 0) + listOnes (c :: r) =
      listOnes (b :: bs) + (if c then 1 else 0) + listOnes r
    rw [listOnes_cons, listOnes_cons]
    omega

lemma moveRight_ones (t : Tape) : tapeOnes (moveRight t) = tapeOnes t := by
  obtain ⟨l, c, r⟩ := t
  cases r with
  | nil =>
    show listOnes (c :: l) + 0 + 0 = listOnes l + (if c then 1 else 0) + 0
    rw [listOnes_cons]
    omega
  | cons b bs =>
    show listOnes (c :: l) + (if b then 1 else 0) + listOnes bs =
      listOnes l + (if c then 1 else 0) + listOnes (b :: bs)
    rw [listOnes_cons, listOnes_cons]
    omega

lemma wm_ones (t : Tape) (b : Bool) (d : Dir) :
    tapeOnes (writeAndMove t b d) ≤ tapeOnes t + 1 := by
  obtain ⟨l, c, r⟩ := t
  have key : tapeOnes ⟨l, b, r⟩ ≤ tapeOnes ⟨l, c, r⟩ + 1 := by
    show listOnes l + (if b then 1 else 0) + listOnes r ≤
      listOnes l + (if c then 1 else 0) + listOnes r + 1
    split_ifs <;> omega
  cases d
  · show tapeOnes (moveLeft ⟨l, b, r⟩) ≤ _
    rw [moveLeft_ones]
    exact key
  · show tapeOnes (moveRight ⟨l, b, r⟩) ≤ _
    rw [moveRight_ones]
    exact key

/-! ### stepping -/

lemma step_none {M : TM} {c : Config M} (h : M.trans c.state c.tape.cur = none) :
    step M c = none := by
  simp only [step, h]

lemma step_some {M : TM} {c : Config M} {q' : Fin M.states} {b : Bool} {d : Dir}
    (h : M.trans c.state c.tape.cur = some (q', b, d)) :
    step M c = some ⟨q', writeAndMove c.tape b d⟩ := by
  simp only [step, h]

lemma halts_succ {M : TM} {t : Nat} {c c' : Config M} {out : Tape}
    (hs : step M c = some c') : haltsAt M (t + 1) c out ↔ haltsAt M t c' out := by
  simp only [haltsAt, hs]

lemma halts_succ_none {M : TM} {t : Nat} {c : Config M} {out : Tape}
    (hs : step M c = none) : ¬ haltsAt M (t + 1) c out := by
  intro h
  simp only [haltsAt, hs] at h

lemma halts_ones (M : TM) : ∀ (t : Nat) (c : Config M) (out : Tape),
    haltsAt M t c out → tapeOnes out ≤ tapeOnes c.tape + t := by
  intro t
  induction t with
  | zero =>
    intro c out h
    obtain ⟨-, h2⟩ := h
    rw [h2]
    omega
  | succ t ih =>
    intro c out h
    cases hs : M.trans c.state c.tape.cur with
    | none => exact absurd h (halts_succ_none (step_none hs))
    | some r =>
      obtain ⟨q', b, d⟩ := r
      have h' := (halts_succ (step_some hs)).1 h
      have h1 := ih _ _ h'
      have h2 := wm_ones c.tape b d
      have h3 : tapeOnes out ≤ tapeOnes (writeAndMove c.tape b d) + t := h1
      omega

lemma p2a (M : TM) (t : Nat) (out : Tape)
    (h : haltsAt M t ⟨M.start, blankTape⟩ out) : tapeOnes out ≤ t := by
  have h0 : tapeOnes blankTape = 0 := rfl
  have h1 : tapeOnes out ≤ tapeOnes blankTape + t := halts_ones M t _ out h
  omega

/-! ### prefix composition -/

def emb (M : TM) (m : Nat) (c : Config M) : Config (composePrefix M m) :=
  ⟨⟨c.state.val, Nat.lt_of_lt_of_le c.state.isLt (Nat.le_add_right M.states m)⟩, c.tape⟩

lemma trans_emb_none (M : TM) (m : Nat) (q : Fin M.states) (b : Bool)
    (h : M.trans q b = none) :
    (composePrefix M m).trans
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right M.states m)⟩ b = none := by
  simp [composePrefix, q.isLt, h]

lemma trans_emb_some (M : TM) (m : Nat) (q : Fin M.states) (b : Bool)
    (q' : Fin M.states) (w : Bool) (d : Dir) (h : M.trans q b = some (q', w, d)) :
    (composePrefix M m).trans
      ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right M.states m)⟩ b =
      some (⟨q'.val, Nat.lt_of_lt_of_le q'.isLt (Nat.le_add_right M.states m)⟩, w, d) := by
  simp [composePrefix, q.isLt, h]

lemma sim (M : TM) (m : Nat) : ∀ (t : Nat) (c : Config M) (out : Tape),
    haltsAt M t c out → haltsAt (composePrefix M m) t (emb M m c) out := by
  intro t
  induction t with
  | zero =>
    intro c out h
    obtain ⟨h1, h2⟩ := h
    exact And.intro (trans_emb_none M m c.state c.tape.cur h1) h2
  | succ t ih =>
    intro c out h
    cases hs : M.trans c.state c.tape.cur with
    | none => exact absurd h (halts_succ_none (step_none hs))
    | some r =>
      obtain ⟨q', w, d⟩ := r
      have h' := (halts_succ (step_some hs)).1 h
      have hs' : step (composePrefix M m) (emb M m c) =
          some (emb M m ⟨q', writeAndMove c.tape w d⟩) :=
        step_some (trans_emb_some M m c.state c.tape.cur q' w d hs)
      exact (halts_succ hs').2 (ih _ _ h')

def P (M : TM) (m i : Nat) (hi : i < m) : Config (composePrefix M m) :=
  ⟨⟨M.states + i, Nat.add_lt_add_left hi M.states⟩, ⟨[], false, List.replicate i true⟩⟩

lemma P_step_next (M : TM) (m i : Nat) (hi : i + 1 < m) :
    step (composePrefix M m) (P M m i (by omega)) = some (P M m (i + 1) hi) := by
  have hn : ¬ (M.states + i < M.states) := by omega
  have hp : M.states + i + 1 < M.states + m := by omega
  have ht : (composePrefix M m).trans (P M m i (by omega)).state (P M m i (by omega)).tape.cur =
      some ((⟨M.states + i + 1, hp⟩ : Fin (composePrefix M m).states), true, Dir.L) := by
    simp [composePrefix, P, hn, hp]
  exact step_some ht

lemma P_step_last (M : TM) (m i : Nat) (hi : i + 1 = m) :
    step (composePrefix M m) (P M m i (by omega)) = some (emb M m ⟨M.start, unaryTape m⟩) := by
  subst hi
  have hn : ¬ (M.states + i < M.states) := by omega
  have hp : ¬ (M.states + i + 1 < M.states + (i + 1)) := by omega
  have ht : (composePrefix M (i + 1)).trans (P M (i + 1) i (by omega)).state
      (P M (i + 1) i (by omega)).tape.cur =
      some ((⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states (i + 1))⟩ :
        Fin (composePrefix M (i + 1)).states), true, Dir.L) := by
    simp [composePrefix, P, hn, hp]
  exact step_some ht

lemma prefix_halts (M : TM) (m t : Nat) (out : Tape)
    (hE : haltsAt (composePrefix M m) t (emb M m ⟨M.start, unaryTape m⟩) out) :
    ∀ (k i : Nat) (hi : i + k + 1 = m),
      haltsAt (composePrefix M m) (t + (k + 1)) (P M m i (by omega)) out := by
  intro k
  induction k with
  | zero =>
    intro i hi
    exact (halts_succ (P_step_last M m i hi)).2 hE
  | succ k ih =>
    intro i hi
    exact (halts_succ (P_step_next M m i (by omega))).2 (ih (i + 1) (by omega))

lemma comp_halts (M : TM) (m : Nat) (f : Nat → Nat) (hM : tmComputes M f) :
    ∃ T out, haltsAt (composePrefix M m) T ⟨(composePrefix M m).start, blankTape⟩ out ∧
      tapeOnes out = f m ∧ f m ≤ T := by
  obtain ⟨t, out, hh, ho⟩ := hM m
  have hE := sim M m t _ out hh
  have key : ∃ T, haltsAt (composePrefix M m) T ⟨(composePrefix M m).start, blankTape⟩ out := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨t, ?_⟩
      have hs : (composePrefix M 0).start =
          ⟨M.start.val, Nat.lt_of_lt_of_le M.start.isLt (Nat.le_add_right M.states 0)⟩ := by
        simp [composePrefix]
      rw [hs]
      exact hE
    · refine ⟨t + ((m - 1) + 1), ?_⟩
      have hs : (composePrefix M m).start = ⟨M.states, Nat.lt_add_of_pos_right hm⟩ := by
        have hm0 : m ≠ 0 := by omega
        simp [composePrefix, hm0]
      rw [hs]
      exact prefix_halts M m t out hE (m - 1) 0 (by omega)
  obtain ⟨T, hT⟩ := key
  have hle := p2a (composePrefix M m) T out hT
  exact ⟨T, out, hT, ho, by omega⟩

lemma p2 : part2_tm_bb_bridge := by
  unfold part2_tm_bb_bridge
  refine ⟨p2a, ?_⟩
  intro α M hM m
  obtain ⟨T, out, hh, ho, hle⟩ := comp_halts M m (fgh α) hM
  refine ⟨rfl, ⟨T, out, hh, ho, hle⟩, fun B hB => ?_, fun B hB => ?_⟩
  · have := hB (composePrefix M m) rfl T out hh
    omega
  · have := hB (composePrefix M m) rfl T out hh
    omega

/-! ### the two concrete machines -/

lemma f0comp : tmComputes tmF0 (fgh (ordNat 0)) := by
  intro n
  cases n with
  | zero => exact ⟨1, ⟨[true], false, []⟩, And.intro rfl rfl, rfl⟩
  | succ k =>
    refine ⟨1, ⟨[true], true, List.replicate k true⟩, And.intro rfl rfl, ?_⟩
    show 1 + 1 + listOnes (List.replicate k true) = k + 1 + 1
    rw [listOnes_replicate]
    omega

abbrev ones (k : Nat) : List Bool := List.replicate k true

def enterR (X R : List Bool) : Tape :=
  match R with
  | [] => ⟨X, false, []⟩
  | b :: bs => ⟨X, b, bs⟩

def enterL (L W : List Bool) : Tape :=
  match L with
  | [] => ⟨[], false, W⟩
  | b :: bs => ⟨bs, b, W⟩

lemma moveRight_eq (X : List Bool) (c : Bool) (R : List Bool) :
    moveRight ⟨X, c, R⟩ = enterR (c :: X) R := by
  cases R <;> rfl

lemma moveLeft_eq (L : List Bool) (c : Bool) (W : List Bool) :
    moveLeft ⟨L, c, W⟩ = enterL L (c :: W) := by
  cases L <;> rfl

lemma ones_append_cons (j : Nat) (W : List Bool) :
    ones j ++ true :: W = true :: (ones j ++ W) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show true :: (ones j ++ true :: W) = true :: (true :: (ones j ++ W))
    rw [ih]

def run (M : TM) : Nat → Config M → Option (Config M)
  | 0, c => some c
  | k + 1, c => (step M c).bind (run M k)

lemma halts_of_run {M : TM} {out : Tape} : ∀ (k : Nat) {t : Nat} {c c' : Config M},
    run M k c = some c' → haltsAt M t c' out → haltsAt M (t + k) c out := by
  intro k
  induction k with
  | zero =>
    intro t c c' h H
    have e : c = c' := Option.some.inj h
    rw [e]
    exact H
  | succ k ih =>
    intro t c c' h H
    cases hs : step M c with
    | none => simp [run, hs] at h
    | some c1 =>
      have h1 : run M k c1 = some c' := by simpa [run, hs] using h
      exact (halts_succ hs).2 (ih h1 H)

lemma chain {M : TM} {Q : Tape → Prop} (k : Nat) {c : Config M} (c' : Config M)
    (h : run M k c = some c') (H : ∃ t out, haltsAt M t c' out ∧ Q out) :
    ∃ t out, haltsAt M t c out ∧ Q out := by
  obtain ⟨t, out, h1, h2⟩ := H
  exact ⟨t + k, out, halts_of_run k h h1, h2⟩

lemma run1 {M : TM} {c c' : Config M} (h : step M c = some c') : run M 1 c = some c' := by
  show (step M c).bind (run M 0) = some c'
  rw [h]
  rfl

abbrev cfg (i : Nat) (h : i < 8) (t : Tape) : Config tmF1 := ⟨⟨i, h⟩, t⟩

lemma f1t (X R : List Bool) : step tmF1 (cfg 1 (by decide) ⟨X, true, R⟩) =
    some (cfg 2 (by decide) (moveRight ⟨X, false, R⟩)) := rfl
lemma f2t (X R : List Bool) : step tmF1 (cfg 2 (by decide) ⟨X, true, R⟩) =
    some (cfg 2 (by decide) (moveRight ⟨X, true, R⟩)) := rfl
lemma f2f (X R : List Bool) : step tmF1 (cfg 2 (by decide) ⟨X, false, R⟩) =
    some (cfg 3 (by decide) (moveRight ⟨X, false, R⟩)) := rfl
lemma f3t (X R : List Bool) : step tmF1 (cfg 3 (by decide) ⟨X, true, R⟩) =
    some (cfg 3 (by decide) (moveRight ⟨X, true, R⟩)) := rfl
lemma f5t (X R : List Bool) : step tmF1 (cfg 5 (by decide) ⟨X, true, R⟩) =
    some (cfg 5 (by decide) (moveLeft ⟨X, true, R⟩)) := rfl
lemma f5f (X R : List Bool) : step tmF1 (cfg 5 (by decide) ⟨X, false, R⟩) =
    some (cfg 6 (by decide) (moveLeft ⟨X, false, R⟩)) := rfl
lemma f6t (X R : List Bool) : step tmF1 (cfg 6 (by decide) ⟨X, true, R⟩) =
    some (cfg 7 (by decide) (moveLeft ⟨X, true, R⟩)) := rfl
lemma f7t (X R : List Bool) : step tmF1 (cfg 7 (by decide) ⟨X, true, R⟩) =
    some (cfg 7 (by decide) (moveLeft ⟨X, true, R⟩)) := rfl
lemma f7f (X R : List Bool) : step tmF1 (cfg 7 (by decide) ⟨X, false, R⟩) =
    some (cfg 1 (by decide) (moveRight ⟨X, false, R⟩)) := rfl

lemma sweepR (i : Nat) (h : i < 8)
    (hq : ∀ X R, step tmF1 (cfg i h ⟨X, true, R⟩) = some (cfg i h (moveRight ⟨X, true, R⟩))) :
    ∀ (j : Nat) (X R : List Bool), run tmF1 j (cfg i h (enterR X (ones j ++ R))) =
      some (cfg i h (enterR (ones j ++ X) R)) := by
  intro j
  induction j with
  | zero =>
    intro X R
    rfl
  | succ j ih =>
    intro X R
    show (step tmF1 (cfg i h ⟨X, true, ones j ++ R⟩)).bind (run tmF1 j) = _
    rw [hq]
    show run tmF1 j (cfg i h (moveRight ⟨X, true, ones j ++ R⟩)) = _
    rw [moveRight_eq, ih, ones_append_cons]
    rfl

lemma sweepL (i : Nat) (h : i < 8)
    (hq : ∀ X R, step tmF1 (cfg i h ⟨X, true, R⟩) = some (cfg i h (moveLeft ⟨X, true, R⟩))) :
    ∀ (j : Nat) (X W : List Bool), run tmF1 j (cfg i h (enterL (ones j ++ X) W)) =
      some (cfg i h (enterL X (ones j ++ W))) := by
  intro j
  induction j with
  | zero =>
    intro X W
    rfl
  | succ j ih =>
    intro X W
    show (step tmF1 (cfg i h ⟨ones j ++ X, true, W⟩)).bind (run tmF1 j) = _
    rw [hq]
    show run tmF1 j (cfg i h (moveLeft ⟨ones j ++ X, true, W⟩)) = _
    rw [moveLeft_eq, ih, ones_append_cons]
    rfl

lemma to6 {Q : Tape → Prop} (a : Nat) (L R : List Bool) (j : Nat)
    (hR : ∀ X, enterR X R = ⟨X, false, ones j⟩)
    (H : ∃ t out, haltsAt tmF1 t
      (cfg 6 (by decide) (enterL (ones a ++ false :: L) (false :: ones (j + 2)))) out ∧ Q out) :
    ∃ t out, haltsAt tmF1 t (cfg 1 (by decide) ⟨L, true, ones a ++ R⟩) out ∧ Q out := by
  apply chain 1 (cfg 2 (by decide) (enterR (false :: L) (ones a ++ R)))
  · apply run1
    rw [f1t, moveRight_eq]
  apply chain a (cfg 2 (by decide) ⟨ones a ++ false :: L, false, ones j⟩)
  · rw [sweepR 2 (by decide) f2t a (false :: L) R, hR]
  apply chain 1 (cfg 3 (by decide) (enterR (false :: (ones a ++ false :: L)) (ones j ++ [])))
  · apply run1
    rw [f2f, moveRight_eq, List.append_nil]
  apply chain j (cfg 3 (by decide) ⟨ones j ++ false :: (ones a ++ false :: L), false, []⟩)
  · rw [sweepR 3 (by decide) f3t j _ []]
    rfl
  apply chain 1
    (cfg 4 (by decide) ⟨true :: (ones j ++ false :: (ones a ++ false :: L)), false, []⟩)
  · exact run1 rfl
  apply chain 1
    (cfg 5 (by decide) (enterL (ones (j + 1) ++ false :: (ones a ++ false :: L)) [true]))
  · exact run1 rfl
  apply chain (j + 1) (cfg 5 (by decide) ⟨ones a ++ false :: L, false, ones (j + 2)⟩)
  · rw [sweepL 5 (by decide) f5t (j + 1) _ [true], ones_append_cons, List.append_nil]
    rfl
  apply chain 1 (cfg 6 (by decide) (enterL (ones a ++ false :: L) (false :: ones (j + 2))))
  · apply run1
    rw [f5f, moveLeft_eq]
  exact H

lemma loop : ∀ (a : Nat) (L R : List Bool) (j : Nat),
    (∀ X, enterR X R = ⟨X, false, ones j⟩) →
    ∃ t out, haltsAt tmF1 t (cfg 1 (by decide) ⟨L, true, ones a ++ R⟩) out ∧
      tapeOnes out = listOnes L + j + 2 * (a + 1) := by
  intro a
  induction a with
  | zero =>
    intro L R j hR
    apply to6 0 L R j hR
    apply chain 1 (cfg 1 (by decide) ⟨false :: L, false, ones (j + 2)⟩)
    · exact run1 rfl
    refine ⟨0, ⟨false :: L, false, ones (j + 2)⟩, And.intro rfl rfl, ?_⟩
    show listOnes L + 0 + listOnes (List.replicate (j + 2) true) = listOnes L + j + 2 * (0 + 1)
    rw [listOnes_replicate]
    omega
  | succ a ih =>
    intro L R j hR
    apply to6 (a + 1) L R j hR
    apply chain 1
      (cfg 7 (by decide) (enterL (ones a ++ false :: L) (true :: false :: ones (j + 2))))
    · apply run1
      show step tmF1 (cfg 6 (by decide) ⟨ones a ++ false :: L, true, false :: ones (j + 2)⟩) = _
      rw [f6t, moveLeft_eq]
    apply chain a (cfg 7 (by decide) ⟨L, false, ones a ++ true :: false :: ones (j + 2)⟩)
    · rw [sweepL 7 (by decide) f7t a (false :: L) _]
      rfl
    apply chain 1 (cfg 1 (by decide) ⟨false :: L, true, ones a ++ false :: ones (j + 2)⟩)
    · apply run1
      rw [f7f, moveRight_eq, ones_append_cons]
      rfl
    obtain ⟨t, out, h1, h2⟩ := ih (false :: L) (false :: ones (j + 2)) (j + 2) (fun _ => rfl)
    refine ⟨t, out, h1, ?_⟩
    rw [h2]
    show listOnes L + (j + 2) + 2 * (a + 1) = listOnes L + j + 2 * (a + 1 + 1)
    omega

lemma f1comp : tmComputes tmF1 (fgh (ordNat 1)) := by
  intro n
  cases n with
  | zero => exact ⟨1, ⟨[false], false, []⟩, And.intro rfl rfl, rfl⟩
  | succ a =>
    obtain ⟨t, out, h1, hout⟩ := loop a [false] [] 0 (fun _ => rfl)
    have e : ones a ++ ([] : List Bool) = ones a := List.append_nil _
    rw [e] at h1
    have hs : step tmF1 ⟨tmF1.start, unaryTape (a + 1)⟩ =
        some (cfg 1 (by decide) ⟨[false], true, ones a⟩) := rfl
    refine ⟨t + 1, out, (halts_succ hs).2 h1, ?_⟩
    rw [hout, h2]
    show 0 + 0 + 2 * (a + 1) = 2 * (a + 1)
    omega

lemma loop_never : ∀ (t : Nat) (c : Config tmLoop) (out : Tape), ¬ haltsAt tmLoop t c out := by
  intro t
  induction t with
  | zero =>
    intro c out h
    obtain ⟨h1, -⟩ := h
    simp [tmLoop] at h1
  | succ t ih =>
    intro c out h
    have hs : step tmLoop c =
        some ⟨⟨0, by decide⟩, writeAndMove c.tape c.tape.cur Dir.R⟩ := rfl
    exact ih _ _ ((halts_succ hs).1 h)

lemma p3 : part3_witnesses := by
  unfold part3_witnesses
  refine ⟨rfl, f0comp, rfl, f1comp, ?_, ?_, ?_, rfl, fun t out => loop_never t _ out⟩
  · intro m hB
    obtain ⟨T, out, hh, ho, hle⟩ := comp_halts tmF0 m _ f0comp
    have h1 := hB (composePrefix tmF0 m) rfl T out hh
    have e : fgh (ordNat 0) m = m + 1 := rfl
    omega
  · intro m hm hB
    obtain ⟨T, out, hh, ho, hle⟩ := comp_halts tmF1 m _ f1comp
    have h1 := hB (composePrefix tmF1 m) rfl T out hh
    have e := h2 m
    omega
  · intro m hm hB
    obtain ⟨T, out, hh, ho, hle⟩ := comp_halts tmF1 m _ f1comp
    have h1 := hB (composePrefix tmF1 m) rfl T out hh
    have e := h2 m
    omega

end OMA.P_mo_103761

/-- The hierarchy facts are inductions on iterates; the bridge simulates a machine inside its
prefix composition after the unary-writing states have run; the doubling machine is verified by
a loop invariant with left and right sweeps over blocks of ones. -/
theorem OMA.solution : type_of% @OMA.S_mo_103761.main :=
  ⟨OMA.P_mo_103761.p1, OMA.P_mo_103761.p2, OMA.P_mo_103761.p3⟩
