import OMAStatements.S_mo_470112
import Mathlib

namespace OMA.P_mo_470112
open OMA.S_mo_470112

theorem lt_trans' (P : IndexedPreorder) {x y z : Nat} (h1 : P.lt x y) (h2 : P.lt y z) : P.lt x z :=
  ⟨P.le_trans _ _ _ h1.1 h2.1, fun h => h2.2 (P.le_trans _ _ _ h h1.1)⟩

theorem lt_asymm' (P : IndexedPreorder) {x y : Nat} (h1 : P.lt x y) (h2 : P.lt y x) : False :=
  h1.2 h2.1

theorem comp_symm (P : IndexedPreorder) {x y : Nat} (h : P.comp x y) : P.comp y x := h.symm

theorem equiv_symm (P : IndexedPreorder) {x y : Nat} (h : P.equiv x y) : P.equiv y x := ⟨h.2, h.1⟩

theorem mono_of_step (P : IndexedPreorder) (c : Nat → Nat) (h : ∀ i, P.lt (c i) (c (i + 1))) :
    ∀ i k, P.lt (c i) (c (i + k + 1)) := by
  intro i k
  induction k with
  | zero => exact h i
  | succ k ih => exact lt_trans' P ih (h _)

theorem anti_of_step (P : IndexedPreorder) (d : Nat → Nat) (h : ∀ i, P.lt (d (i + 1)) (d i)) :
    ∀ i k, P.lt (d (i + k + 1)) (d i) := by
  intro i k
  induction k with
  | zero => exact h i
  | succ k ih => exact lt_trans' P (h _) ih

theorem gap_facts (P : IndexedPreorder) (c d : Nat → Nat) (hg : IsGap P c d) :
    (∀ i j, i < j → P.lt (c i) (c j)) ∧ (∀ i j, i < j → P.lt (d j) (d i)) ∧
    (∀ i j, P.lt (c i) (d j)) := by
  have hc := mono_of_step P c (fun i => (hg.1 i).1)
  have hd := anti_of_step P d (fun i => (hg.1 i).2.2)
  have hcd : ∀ i, P.lt (c i) (d i) := by
    intro i
    cases i with
    | zero => exact lt_trans' P (hg.1 0).1 (lt_trans' P (hg.1 0).2.1 (hg.1 0).2.2)
    | succ i => exact (hg.1 i).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hc i k
  · intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    exact hd i k
  · intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact lt_trans' P (hc i k) (hcd _)
    · exact hcd i
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      exact lt_trans' P (hcd _) (hd j k)

open Classical in
noncomputable def step (P : EffectiveDensePreorder) (i : Nat) (cd : Nat × Nat) : Nat × Nat :=
  if P.lt cd.1 i ∧ P.lt i cd.2 then (P.mid cd.1 i, P.mid (P.mid cd.1 i) i)
  else (P.mid cd.1 cd.2, P.mid (P.mid cd.1 cd.2) cd.2)

noncomputable def pairs (P : EffectiveDensePreorder) (a b : Nat) : Nat → Nat × Nat
  | 0 => (P.mid a b, P.mid (P.mid a b) b)
  | i + 1 => step P i (pairs P a b i)

theorem step_spec (P : EffectiveDensePreorder) (i : Nat) (cd : Nat × Nat)
    (h : P.lt cd.1 cd.2) :
    P.lt cd.1 (step P i cd).1 ∧ P.lt (step P i cd).1 (step P i cd).2 ∧
      P.lt (step P i cd).2 cd.2 := by
  unfold step
  split_ifs with hi
  · have h1 := P.mid_spec _ _ hi.1
    have h2 := P.mid_spec _ _ h1.2
    exact ⟨h1.1, h2.1, lt_trans' _ h2.2 hi.2⟩
  · have h1 := P.mid_spec _ _ h
    have h2 := P.mid_spec _ _ h1.2
    exact ⟨h1.1, h2.1, h2.2⟩

theorem pairs_spec (P : EffectiveDensePreorder) (a b : Nat) (hab : P.lt a b) :
    ∀ i, P.lt a (pairs P a b i).1 ∧ P.lt (pairs P a b i).1 (pairs P a b i).2 ∧
      P.lt (pairs P a b i).2 b := by
  intro i
  induction i with
  | zero =>
    have h1 := P.mid_spec _ _ hab
    have h2 := P.mid_spec _ _ h1.2
    exact ⟨h1.1, h2.1, h2.2⟩
  | succ i ih =>
    have := step_spec P i _ ih.2.1
    exact ⟨lt_trans' _ ih.1 this.1, this.2.1, lt_trans' _ this.2.2 ih.2.2⟩

theorem part2 (P : EffectiveDensePreorder) (a b : Nat) (hab : P.lt a b) :
    ∃ c d, IsIntervalGap P.toIndexedPreorder a b c d := by
  refine ⟨fun i => (pairs P a b i).1, fun i => (pairs P a b i).2, ⟨?_, ?_⟩, ?_⟩
  · intro i
    have := step_spec P i _ (pairs_spec P a b hab i).2.1
    exact ⟨this.1, this.2.1, this.2.2⟩
  · rintro ⟨e, he⟩
    have h := he (e + 1)
    have hin := he e
    simp only [pairs, step, if_pos hin] at h
    have h1 := P.mid_spec _ _ hin.1
    have h2 := P.mid_spec _ _ h1.2
    exact lt_asymm' _ h.2 h2.2
  · intro i
    exact ⟨(pairs_spec P a b hab i).1, (pairs_spec P a b hab i).2.2⟩

theorem list_max (P : IndexedPreorder) :
    ∀ L : List Nat, (∀ x ∈ L, ∀ y ∈ L, P.comp x y) → L ≠ [] → ∃ m ∈ L, ∀ x ∈ L, P.le x m
  | [], _, h => absurd rfl h
  | [x], _, _ => ⟨x, by simp, fun y hy => by simp at hy; subst hy; exact P.le_refl _⟩
  | x :: y :: L, hc, _ => by
    obtain ⟨m, hm, hmax⟩ := list_max P (y :: L)
      (fun u hu v hv => hc u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) (by simp)
    rcases hc x (by simp) m (List.mem_cons_of_mem _ hm) with h | h
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hmax z hz
    · refine ⟨x, by simp, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact P.le_refl _
      · exact P.le_trans _ _ _ (hmax z hz) h

open Classical in
noncomputable def gChain (P : IndexedPreorder) (a : Nat) : Nat → Bool :=
  WellFounded.fix (r := (· < ·)) wellFounded_lt
    (fun n ih => decide (P.comp n a ∧ ∀ m (h : m < n), ih m h = true → P.comp n m))

theorem gChain_iff (P : IndexedPreorder) (a n : Nat) :
    gChain P a n = true ↔ (P.comp n a ∧ ∀ m, m < n → gChain P a m = true → P.comp n m) := by
  rw [gChain, WellFounded.fix_eq]; simp

open Classical in
noncomputable def gAnti (P : IndexedPreorder) (a : Nat) : Nat → Bool :=
  WellFounded.fix (r := (· < ·)) wellFounded_lt
    (fun n ih => decide ((P.comp n a → P.equiv n a) ∧
      ∀ m (h : m < n), ih m h = true → P.comp n m → P.equiv n m))

theorem gAnti_iff (P : IndexedPreorder) (a n : Nat) :
    gAnti P a n = true ↔ ((P.comp n a → P.equiv n a) ∧
      ∀ m, m < n → gAnti P a m = true → P.comp n m → P.equiv n m) := by
  rw [gAnti, WellFounded.fix_eq]; simp

theorem part4 (P : IndexedPreorder) (a : Nat) :
    (∃ C : Nat → Bool, C a = true ∧ IsMaximalChain P (fun x => C x = true)) ∧
    (∃ A : Nat → Bool, A a = true ∧ IsMaximalAntichain P (fun x => A x = true)) := by
  constructor
  · have ha : gChain P a a = true := by
      rw [gChain_iff]
      exact ⟨Or.inl (P.le_refl a), fun m _ hm => comp_symm P ((gChain_iff P a m).1 hm).1⟩
    refine ⟨gChain P a, ha, ?_, ?_⟩
    · intro x y hx hy
      rcases lt_trichotomy x y with h | rfl | h
      · exact comp_symm P (((gChain_iff P a y).1 hy).2 x h hx)
      · exact Or.inl (P.le_refl x)
      · exact ((gChain_iff P a x).1 hx).2 y h hy
    · intro e he
      refine ⟨e, ?_, P.le_refl e, P.le_refl e⟩
      show gChain P a e = true
      rw [gChain_iff]
      exact ⟨comp_symm P (he a ha), fun m _ hm => comp_symm P (he m hm)⟩
  · have ha : gAnti P a a = true := by
      rw [gAnti_iff]
      exact ⟨fun _ => ⟨P.le_refl a, P.le_refl a⟩,
        fun m _ hm hc => equiv_symm P (((gAnti_iff P a m).1 hm).1 (comp_symm P hc))⟩
    refine ⟨gAnti P a, ha, ?_, ?_⟩
    · intro x y hx hy hc
      rcases lt_trichotomy x y with h | rfl | h
      · exact equiv_symm P (((gAnti_iff P a y).1 hy).2 x h hx (comp_symm P hc))
      · exact ⟨P.le_refl x, P.le_refl x⟩
      · exact ((gAnti_iff P a x).1 hx).2 y h hy hc
    · intro e
      by_contra hne
      push Not at hne
      have he : gAnti P a e = true := by
        rw [gAnti_iff]
        exact ⟨fun hc => absurd (comp_symm P hc) (hne a ha),
          fun m _ hm hc => absurd (comp_symm P hc) (hne m hm)⟩
      exact hne e he (Or.inl (P.le_refl e))

noncomputable def fq (n : Nat) : ℚ := (Denumerable.eqv ℚ).symm (n / 4)

theorem fq_mk (r : ℚ) (p : Nat) (hp : p < 4) : fq (4 * (Denumerable.eqv ℚ) r + p) = r := by
  unfold fq
  have : (4 * (Denumerable.eqv ℚ) r + p) / 4 = (Denumerable.eqv ℚ) r := by omega
  rw [this, Equiv.symm_apply_apply]

noncomputable def exP : EffectiveDensePreorder where
  le x y := x % 2 = y % 2 ∧ fq x ≤ fq y
  le_refl x := ⟨rfl, le_refl _⟩
  le_trans x y z h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  leBool x y := decide (x % 2 = y % 2 ∧ fq x ≤ fq y)
  leBool_iff x y := by simp
  mid x y := 4 * (Denumerable.eqv ℚ) ((fq x + fq y) / 2) + x % 2
  mid_spec x y h := by
    obtain ⟨⟨hp, hle⟩, hn⟩ := h
    have hlt : fq x < fq y := lt_of_le_of_ne hle (fun he => hn ⟨hp.symm, he.symm ▸ le_refl _⟩)
    have hf : fq (4 * (Denumerable.eqv ℚ) ((fq x + fq y) / 2) + x % 2) = (fq x + fq y) / 2 :=
      fq_mk _ _ (by omega)
    have hm : (4 * (Denumerable.eqv ℚ) ((fq x + fq y) / 2) + x % 2) % 2 = x % 2 := by omega
    refine ⟨⟨⟨hm.symm, ?_⟩, ?_⟩, ⟨⟨hm.trans hp, ?_⟩, ?_⟩⟩
    · rw [hf]; linarith
    · rintro ⟨_, h⟩; rw [hf] at h; linarith
    · rw [hf]; linarith
    · rintro ⟨_, h⟩; rw [hf] at h; linarith

end OMA.P_mo_470112

open OMA.S_mo_470112 OMA.P_mo_470112 in
/-- Gap facts by transitivity; interval gaps by diagonalizing against every index with the
uniform midpoint; no finite maximal chains via a top element and density; greedy maximal
chains/antichains; and an explicit two-copy rational model. -/
theorem OMA.solution : type_of% @OMA.S_mo_470112.main := by
  refine ⟨?_, fun P a b hab => part2 P a b hab, ?_, fun P a => part4 P.toIndexedPreorder a, ?_, ?_⟩
  · intro P c d hg
    have hf := gap_facts P c d hg
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro a b ha hb
      refine ⟨hg, fun i => ⟨?_, ?_⟩⟩
      · cases i with
        | zero => exact ha
        | succ i => exact lt_trans' P ha (hf.1 0 (i + 1) (by omega))
      · cases i with
        | zero => exact hb
        | succ i => exact lt_trans' P (hf.2.1 0 (i + 1) (by omega)) hb
    · intro a b f hgap hf'
      have hmono : ∀ i, i ≤ f i := by
        intro i
        induction i with
        | zero => omega
        | succ i ih => have := hf' i; omega
      have hcm : ∀ i, P.le (c i) (c (f i)) := by
        intro i
        rcases Nat.lt_or_eq_of_le (hmono i) with h | h
        · exact (hf.1 _ _ h).1
        · rw [← h]; exact P.le_refl _
      have hdm : ∀ i, P.le (d (f i)) (d i) := by
        intro i
        rcases Nat.lt_or_eq_of_le (hmono i) with h | h
        · exact (hf.2.1 _ _ h).1
        · rw [← h]; exact P.le_refl _
      refine ⟨⟨fun i => ⟨hf.1 _ _ (hf' i), hf.2.2 _ _, hf.2.1 _ _ (hf' i)⟩, ?_⟩,
        fun i => hgap.2 (f i)⟩
      rintro ⟨e, he⟩
      apply hg.2
      refine ⟨e, fun i => ⟨⟨P.le_trans _ _ _ (hcm i) (he i).1.1, fun h => (he i).1.2
        (P.le_trans _ _ _ h (hcm i))⟩, ⟨P.le_trans _ _ _ (he i).2.1 (hdm i), fun h =>
        (he i).2.2 (P.le_trans _ _ _ (hdm i) h)⟩⟩⟩
    · rintro ⟨e, he⟩
      apply hg.2
      refine ⟨e, fun i => ?_⟩
      obtain ⟨j, hij, h1, h2⟩ := he i
      rcases Nat.lt_or_eq_of_le hij with h | h
      · exact ⟨lt_trans' P (hf.1 _ _ h) h1, lt_trans' P h2 (hf.2.1 _ _ h)⟩
      · subst h; exact ⟨h1, h2⟩
  · intro P hd a b hab ⟨L, ⟨hint, hch⟩, hmax⟩
    by_cases hL : L = []
    · subst hL
      obtain ⟨z, hz1, hz2⟩ := hd a b hab
      obtain ⟨x, hx, _⟩ := hmax z hz1 hz2 (fun x hx => by simp at hx)
      simp at hx
    · obtain ⟨m, hm, hmx⟩ := list_max P L (fun x hx y hy => hch x y hx hy) hL
      obtain ⟨z, hz1, hz2⟩ := hd m b (hint m hm).2
      obtain ⟨x, hx, hxz⟩ := hmax z (lt_trans' P (hint m hm).1 hz1) hz2
        (fun x hx => Or.inl (P.le_trans _ _ _ (hmx x hx) hz1.1))
      exact hz1.2 (P.le_trans _ _ _ hxz.2 (hmx x hx))
  · intro P S a b hS ha hab
    obtain ⟨y, hy, hyb⟩ := hS.2 b
    refine ⟨y, hy, fun he => ?_, fun hc => ?_⟩
    · rcases hyb with h | h
      · exact hab (Or.inl (P.le_trans _ _ _ he.1 h))
      · exact hab (Or.inr (P.le_trans _ _ _ h he.2))
    · have he := hS.1 a y ha hy hc
      rcases hyb with h | h
      · exact hab (Or.inl (P.le_trans _ _ _ he.1 h))
      · exact hab (Or.inr (P.le_trans _ _ _ h he.2))
  · refine ⟨exP, ⟨0, 1, ?_⟩, ⟨0, 2, by decide, ?_⟩, ?_, ?_⟩
    · rintro (h | h) <;> exact absurd h.1 (by decide)
    · refine ⟨⟨rfl, le_of_eq ?_⟩, ⟨rfl, le_of_eq ?_⟩⟩ <;> rfl
    · have hb : exP.lt 0 (4 * (Denumerable.eqv ℚ) (fq 0 + 1) + 0) := by
        have hf := fq_mk (fq 0 + 1) 0 (by decide)
        refine ⟨⟨by omega, ?_⟩, fun h => ?_⟩
        · show fq 0 ≤ fq (4 * (Denumerable.eqv ℚ) (fq 0 + 1) + 0)
          rw [hf]; linarith
        · have h2 : fq (4 * (Denumerable.eqv ℚ) (fq 0 + 1) + 0) ≤ fq 0 := h.2
          rw [hf] at h2; linarith
      exact ⟨_, _, hb, part2 exP _ _ hb⟩
    · refine ⟨fun x => decide (x / 4 = 0), ⟨?_, ?_⟩, 0, 1, rfl, rfl, ?_⟩
      · intro x y hx hy hc
        simp only [decide_eq_true_eq] at hx hy
        have hfe : fq x = fq y := by unfold fq; rw [hx, hy]
        have hp : x % 2 = y % 2 := by
          rcases hc with h | h
          · exact h.1
          · exact h.1.symm
        exact ⟨⟨hp, hfe.le⟩, ⟨hp.symm, hfe.ge⟩⟩
      · intro e
        refine ⟨e % 2, by simp; omega, ?_⟩
        rcases le_total (fq (e % 2)) (fq e) with h | h
        · exact Or.inl ⟨by omega, h⟩
        · exact Or.inr ⟨by omega, h⟩
      · rintro (h | h) <;> exact absurd h.1 (by decide)
