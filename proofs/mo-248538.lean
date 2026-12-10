import OMAStatements.S_mo_248538
import Mathlib

open OMA.S_mo_248538 in
/-- Direct elementary verification of each clause by explicit witnesses (pointwise max/stem extensions, shifts by subtraction). -/
theorem OMA.solution : type_of% @OMA.S_mo_248538.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p
    exact ⟨le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
  · rintro p q r ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    refine ⟨h1.trans g1, fun k => (h2 k).trans (g2 k), fun k hk => ?_⟩
    rw [g3 k (lt_of_lt_of_le hk h1), h3 k hk]
  · rintro ⟨pm, pf⟩ ⟨qm, qf⟩ ⟨h1, h2, _⟩ ⟨g1, g2, _⟩
    simp only at h1 h2 g1 g2
    have : pm = qm := le_antisymm h1 g1
    subst this
    have : pf = qf := funext fun k => le_antisymm (h2 k) (g2 k)
    subst this
    rfl
  · intro p q
    constructor
    · rintro ⟨r, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩⟩
      rcases le_total p.1 q.1 with hpq | hpq
      · left
        refine ⟨hpq, fun k hk => ?_, fun k _ hk2 => ?_⟩
        · rw [← h3 k hk, g3 k (lt_of_lt_of_le hk hpq)]
        · rw [← g3 k hk2]; exact h2 k
      · right
        refine ⟨hpq, fun k hk => ?_, fun k _ hk2 => ?_⟩
        · rw [← g3 k hk, h3 k (lt_of_lt_of_le hk hpq)]
        · rw [← h3 k hk2]; exact g2 k
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨(q.1, fun k => if k < q.1 then q.2 k else max (p.2 k) (q.2 k)), ⟨h1, fun k => ?_, fun k hk => ?_⟩,
          ⟨le_rfl, fun k => ?_, fun k hk => ?_⟩⟩
        · simp only
          split_ifs with hk
          · by_cases hk' : k < p.1
            · rw [h2 k hk']
            · exact h3 k (not_lt.mp hk') hk
          · exact le_max_left _ _
        · simp only [if_pos (lt_of_lt_of_le hk h1)]
          exact (h2 k hk).symm
        · simp only
          split_ifs
          · exact le_rfl
          · exact le_max_right _ _
        · simp only [if_pos hk]
      · refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (q.2 k)), ⟨le_rfl, fun k => ?_, fun k hk => ?_⟩,
          ⟨h1, fun k => ?_, fun k hk => ?_⟩⟩
        · simp only
          split_ifs
          · exact le_rfl
          · exact le_max_left _ _
        · simp only [if_pos hk]
        · simp only
          split_ifs with hk
          · by_cases hk' : k < q.1
            · rw [h2 k hk']
            · exact h3 k (not_lt.mp hk') hk
          · exact le_max_right _ _
        · simp only [if_pos (lt_of_lt_of_le hk h1)]
          exact (h2 k hk).symm
  · intro p q h1 h2
    refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (q.2 k)), ⟨le_rfl, fun k => ?_, fun k hk => ?_⟩,
      ⟨h1.ge, fun k => ?_, fun k hk => ?_⟩⟩
    · simp only
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    · simp only [if_pos hk]
    · simp only
      split_ifs with hk
      · rw [h2 k hk]
      · exact le_max_right _ _
    · simp only [if_pos (h1 ▸ hk)]
      exact h2 k (h1 ▸ hk)
  · intro a
    refine ⟨⟨fun k hk => absurd hk (Nat.not_lt_zero _), fun k => Nat.zero_le _⟩, ?_, ?_⟩
    · rintro p q ⟨h1, h2, h3⟩ ⟨g1, g2⟩
      refine ⟨fun k hk => ?_, fun k => (h2 k).trans (g2 k)⟩
      rw [g1 k (lt_of_lt_of_le hk h1), h3 k hk]
    · rintro p q ⟨h1, h2⟩ ⟨g1, g2⟩
      refine ⟨(max p.1 q.1, a), ⟨le_max_left _ _, h2, fun k hk => (h1 k hk)⟩,
        ⟨le_max_right _ _, g2, fun k hk => (g1 k hk)⟩, fun _ _ => rfl, fun _ => le_rfl⟩
  · intro h p
    refine ⟨(p.1, fun k => if k < p.1 then p.2 k else max (p.2 k) (h k)), ⟨le_rfl, fun k => ?_, fun k hk => ?_⟩,
      fun k hk => ?_⟩
    · simp only
      split_ifs
      · exact le_rfl
      · exact le_max_left _ _
    · simp only [if_pos hk]
    · simp only at hk ⊢
      rw [if_neg (not_lt.mpr hk)]
      exact le_max_right _ _
  · rintro a h ⟨p, ⟨_, h2⟩, h3⟩
    exact ⟨p.1, fun k hk => (h3 k hk).trans (h2 k)⟩
  · intro a
    refine ⟨fun p q => ?_, fun b p => ?_, fun E hE p => ?_, fun b E => ?_⟩
    · simp only [domLe, domShift]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun k => Nat.add_le_add_left (h2 k) _, fun k hk => by rw [h3 k hk]⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, fun k => Nat.le_of_add_le_add_left (h2 k), fun k hk => Nat.add_left_cancel (h3 k hk)⟩
    · simp only [domFilter, domShift]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun k hk => by rw [h1 k hk], fun k => Nat.add_le_add_left (h2 k) _⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun k hk => Nat.add_left_cancel (h1 k hk), fun k => Nat.le_of_add_le_add_left (h2 k)⟩
    · obtain ⟨q', ⟨h1, h2, h3⟩, hq'⟩ := hE (domShift a p)
      simp only [domShift] at h1 h2 h3
      refine ⟨(q'.1, fun k => q'.2 k - a k), ⟨h1, fun k => ?_, fun k hk => ?_⟩, ?_⟩
      · have := h2 k; simp only; omega
      · have := h3 k hk; simp only; omega
      · have : domShift a (q'.1, fun k => q'.2 k - a k) = q' := by
          rcases q' with ⟨m, f⟩
          simp only [domShift, Prod.mk.injEq, true_and]
          funext k
          have := h2 k
          simp only at this
          omega
        simpa [this] using hq'
    · rintro ⟨p, hp, hE⟩
      refine ⟨domShift a p, ?_, hE⟩
      obtain ⟨h1, h2⟩ := hp
      refine ⟨fun k hk => ?_, fun k => ?_⟩
      · simp only [domShift] at hk ⊢; rw [h1 k hk]
      · simp only [domShift]; exact Nat.add_le_add_left (h2 k) _
  · intro N c p
    let k := max N (max p.1.1 p.2.1)
    refine ⟨((k + 1, fun j => if j = k then p.2.2 k + p.1.2 k + c else p.1.2 j),
             (k + 1, fun j => if j = k then p.2.2 k + p.1.2 k else p.2.2 j)), ⟨⟨?_, fun j => ?_, fun j hj => ?_⟩,
             ⟨?_, fun j => ?_, fun j hj => ?_⟩⟩, k, ?_, ?_, ?_, ?_⟩
    · simp only; omega
    · simp only; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · simp only; rw [if_neg (by omega)]
    · simp only; omega
    · simp only; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · simp only; rw [if_neg (by omega)]
    · omega
    · simp only; omega
    · simp only; omega
    · simp
  · intro N p
    let k := max N (max p.1.1 p.2.1)
    refine ⟨((k + 1, fun j => if j = k then p.2.2 k + p.1.2 k else p.1.2 j),
             (k + 1, fun j => if j = k then p.2.2 k + p.1.2 k else p.2.2 j)), ⟨⟨?_, fun j => ?_, fun j hj => ?_⟩,
             ⟨?_, fun j => ?_, fun j hj => ?_⟩⟩, k, ?_, ?_, ?_, ?_⟩
    · simp only; omega
    · simp only; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · simp only; rw [if_neg (by omega)]
    · simp only; omega
    · simp only; split_ifs with h
      · subst h; omega
      · exact le_rfl
    · simp only; rw [if_neg (by omega)]
    · omega
    · simp only; omega
    · simp only; omega
    · simp
  · intro a b H
    have key : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a k = 0 := by
      intro N
      obtain ⟨p, ⟨h1, _⟩, ⟨g1, _⟩, k, hk, hk1, hk2, hle⟩ := H N
      refine ⟨k, hk, ?_⟩
      have e1 := h1 k hk1
      have e2 := g1 k hk2
      simp only at e1
      omega
    refine ⟨key, ?_⟩
    rintro ⟨p, ⟨_, h2⟩, h3⟩
    obtain ⟨k, hk, hk0⟩ := key p.1
    have : 1 ≤ a k := (h3 k hk).trans (h2 k)
    omega
  · intro a b H N c
    obtain ⟨p, ⟨h1, _⟩, ⟨g1, _⟩, k, hk, hk1, hk2, heq⟩ := H N c
    refine ⟨k, hk, ?_⟩
    have e1 := h1 k hk1
    have e2 := g1 k hk2
    simp only at e1
    omega
  · intro P le hrefl _ F G hFG hdir
    have hq : ∀ x : P, G x → quotientPred le F x := by
      intro x hx q hFq
      obtain ⟨z, h1, h2, _⟩ := hdir x q hx (hFG q hFq)
      exact ⟨z, h1, h2⟩
    refine ⟨hq, fun E hE => ?_⟩
    have hD : ∀ p : P, ∃ q : P, le p q ∧ (E q ∨ ¬ quotientPred le F q) := by
      intro p
      by_cases hp : quotientPred le F p
      · obtain ⟨q, _, hpq, hEq⟩ := hE p hp
        exact ⟨q, hpq, Or.inl hEq⟩
      · exact ⟨p, hrefl p, Or.inr hp⟩
    refine ⟨hD, fun hgen => ?_⟩
    obtain ⟨p, hGp, hp⟩ := hgen _ hD
    rcases hp with hp | hp
    · exact ⟨p, hGp, hp⟩
    · exact absurd (hq p hGp) hp
