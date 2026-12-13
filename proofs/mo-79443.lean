import OMAStatements.S_mo_79443
import Mathlib

namespace OMA.P_mo_79443
open OMA.S_mo_79443

variable {k : Type} [CommRing k] {n : ℕ}

lemma sum_as_univ (s : Finset (Fin n)) (f : Fin n → k) :
    ∑ a ∈ s, f a = ∑ a, if a ∈ s then f a else 0 := by
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext; simp

lemma ite_nest (p q : Prop) [Decidable p] [Decidable q] (A B : k) :
    (if p then A * (if q then B else 0) else 0) = if p ∧ q then A * B else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma ite_cong (p q : Prop) [Decidable p] [Decidable q] (A B : k) (h : p ↔ q)
    (hAB : q → A = B) : (if p then A else 0) = if q then B else 0 := by
  by_cases hq : q
  · rw [if_pos (h.2 hq), if_pos hq, hAB hq]
  · rw [if_neg (fun hp => hq (h.1 hp)), if_neg hq]

lemma cfs (T : Finset (Fin n)) (c : Fin n) (h : c ∈ T) (p : Fin n → Prop) [DecidablePred p] :
    (T.filter p).card = ((T.erase c).filter p).card + if p c then 1 else 0 := by
  have hT : ((insert c (T.erase c)).filter p).card = (T.filter p).card := by
    rw [Finset.insert_erase h]
  rw [← hT, Finset.filter_insert]
  by_cases hp : p c
  · rw [if_pos hp, if_pos hp, Finset.card_insert_of_notMem]
    simp
  · rw [if_neg hp, if_neg hp, add_zero]

lemma pos_erase (S : Finset (Fin n)) (c : Fin n) (h : c ∈ S) : pos (S.erase c) c = pos S c := by
  unfold pos
  rw [cfs S c h (· < c), if_neg (lt_irrefl c), add_zero]

lemma inv_el (S T : Finset (Fin n)) (c : Fin n) (h : c ∈ S) :
    invCount S T = invCount (S.erase c) T + pos T c := by
  unfold invCount pos
  exact (Finset.sum_erase_add _ _ h).symm

lemma inv_er (S T : Finset (Fin n)) (c : Fin n) (h : c ∈ T) :
    invCount S T = invCount S (T.erase c) + (S.filter (c < ·)).card := by
  unfold invCount
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact cfs T c h (· < a)

lemma pos_gt (S : Finset (Fin n)) (c : Fin n) (hc : c ∉ S) :
    pos S c + (S.filter (c < ·)).card = S.card := by
  have : S.filter (c < ·) = S.filter (fun x => ¬ x < c) :=
    Finset.filter_congr (fun x hx => ⟨fun h => not_lt.2 h.le,
      fun h => lt_of_le_of_ne (not_lt.1 h) (fun e => hc (e ▸ hx))⟩)
  unfold pos
  rw [this]
  exact Finset.card_filter_add_card_filter_not _

lemma pos_gt' (S : Finset (Fin n)) (c : Fin n) (h : c ∈ S) :
    pos S c + (S.filter (c < ·)).card + 1 = S.card := by
  have h1 := pos_gt (S.erase c) c (Finset.notMem_erase c S)
  rw [pos_erase S c h] at h1
  have h2 := cfs S c h (c < ·)
  rw [if_neg (lt_irrefl c), add_zero] at h2
  have h3 := Finset.card_erase_add_one h
  omega

lemma pos_union (A B : Finset (Fin n)) (c : Fin n) (h : Disjoint A B) :
    pos (A ∪ B) c = pos A c + pos B c := by
  unfold pos
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma posIns_lt {U : Finset (Fin n)} {a b : Fin n} (h : a ∉ U) (hab : a < b) :
    pos (insert a U) b = pos U b + 1 := by
  unfold pos
  rw [Finset.filter_insert, if_pos hab, Finset.card_insert_of_notMem]
  simp [h]

lemma posIns_gt {U : Finset (Fin n)} {a b : Fin n} (hab : ¬ a < b) :
    pos (insert a U) b = pos U b := by
  unfold pos
  rw [Finset.filter_insert, if_neg hab]

lemma bb (S U : Finset (Fin n)) :
    boundary (basis k S) U = ∑ a ∈ S, if U = S.erase a then (-1 : k) ^ pos S a else 0 := by
  show ∑ a ∈ Uᶜ, (-1 : k) ^ pos U a * (if insert a U = S then 1 else 0) = _
  rw [sum_as_univ Uᶜ, sum_as_univ S]
  apply Finset.sum_congr rfl
  intro a _
  rw [ite_nest, ← ite_and]
  refine ite_cong _ _ _ _ ?_ ?_
  · constructor
    · rintro ⟨ha, rfl⟩
      exact ⟨Finset.mem_insert_self _ _, (Finset.erase_insert (Finset.mem_compl.1 ha)).symm⟩
    · rintro ⟨ha, rfl⟩
      exact ⟨by simp, Finset.insert_erase ha⟩
  · rintro ⟨ha, rfl⟩
    rw [pos_erase S a ha, mul_one]

lemma wedge_basis_right (x : Finset (Fin n) → k) (T U : Finset (Fin n)) :
    wedge x (basis k T) U =
      ∑ S' : Finset (Fin n), if Disjoint S' T ∧ S' ∪ T = U
        then (-1 : k) ^ invCount S' T * x S' else 0 := by
  show ∑ S' : Finset (Fin n), ∑ T' : Finset (Fin n),
    (if Disjoint S' T' ∧ S' ∪ T' = U
      then (-1 : k) ^ invCount S' T' * x S' * (if T' = T then 1 else 0) else 0) = _
  apply Finset.sum_congr rfl
  intro S' _
  rw [Finset.sum_eq_single T]
  · rw [if_pos rfl, mul_one]
  · intro T' _ hne
    rw [if_neg hne, mul_zero, ite_self]
  · intro h
    exact absurd (Finset.mem_univ T) h

lemma wedge_basis_left (S : Finset (Fin n)) (y : Finset (Fin n) → k) (U : Finset (Fin n)) :
    wedge (basis k S) y U =
      ∑ T' : Finset (Fin n), if Disjoint S T' ∧ S ∪ T' = U
        then (-1 : k) ^ invCount S T' * y T' else 0 := by
  show ∑ S' : Finset (Fin n), ∑ T' : Finset (Fin n),
    (if Disjoint S' T' ∧ S' ∪ T' = U
      then (-1 : k) ^ invCount S' T' * (if S' = S then 1 else 0) * y T' else 0) = _
  rw [Finset.sum_eq_single S]
  · apply Finset.sum_congr rfl
    intro T' _
    rw [if_pos rfl, mul_one]
  · intro S' _ hne
    apply Finset.sum_eq_zero
    intro T' _
    rw [if_neg hne, mul_zero, zero_mul, ite_self]
  · intro h
    exact absurd (Finset.mem_univ S) h

lemma wedge_bb (S T U : Finset (Fin n)) :
    wedge (basis k S) (basis k T) U =
      if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T else 0 := by
  rw [wedge_basis_right, Finset.sum_eq_single S]
  · show (if Disjoint S T ∧ S ∪ T = U
      then (-1 : k) ^ invCount S T * (if S = S then 1 else 0) else 0) =
      (if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T else 0)
    rw [if_pos rfl, mul_one]
  · intro S' _ hne
    show (if Disjoint S' T ∧ S' ∪ T = U
      then (-1 : k) ^ invCount S' T * (if S' = S then 1 else 0) else 0) = 0
    rw [if_neg hne, mul_zero, ite_self]
  · intro h
    exact absurd (Finset.mem_univ S) h

lemma wedge_dl (S T U : Finset (Fin n)) :
    wedge (boundary (basis k S)) (basis k T) U =
      ∑ a ∈ S, if Disjoint (S.erase a) T ∧ S.erase a ∪ T = U
        then (-1 : k) ^ invCount (S.erase a) T * (-1) ^ pos S a else 0 := by
  rw [wedge_basis_right]
  have key : ∀ S' : Finset (Fin n),
      (if Disjoint S' T ∧ S' ∪ T = U
        then (-1 : k) ^ invCount S' T * boundary (basis k S) S' else 0) =
      ∑ a ∈ S, if S' = S.erase a then
        (if Disjoint (S.erase a) T ∧ S.erase a ∪ T = U
          then (-1 : k) ^ invCount (S.erase a) T * (-1) ^ pos S a else 0) else 0 := by
    intro S'
    rw [bb]
    by_cases h : Disjoint S' T ∧ S' ∪ T = U
    · rw [if_pos h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases e : S' = S.erase a
      · subst e
        rw [if_pos rfl, if_pos rfl, if_pos h]
      · rw [if_neg e, if_neg e, mul_zero]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases e : S' = S.erase a
      · subst e
        rw [if_pos rfl, if_neg h]
      · rw [if_neg e]
  refine (Finset.sum_congr rfl (fun S' _ => key S')).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma wedge_dr (S T U : Finset (Fin n)) :
    wedge (basis k S) (boundary (basis k T)) U =
      ∑ b ∈ T, if Disjoint S (T.erase b) ∧ S ∪ T.erase b = U
        then (-1 : k) ^ invCount S (T.erase b) * (-1) ^ pos T b else 0 := by
  rw [wedge_basis_left]
  have key : ∀ T' : Finset (Fin n),
      (if Disjoint S T' ∧ S ∪ T' = U
        then (-1 : k) ^ invCount S T' * boundary (basis k T) T' else 0) =
      ∑ b ∈ T, if T' = T.erase b then
        (if Disjoint S (T.erase b) ∧ S ∪ T.erase b = U
          then (-1 : k) ^ invCount S (T.erase b) * (-1) ^ pos T b else 0) else 0 := by
    intro T'
    rw [bb]
    by_cases h : Disjoint S T' ∧ S ∪ T' = U
    · rw [if_pos h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases e : T' = T.erase b
      · subst e
        rw [if_pos rfl, if_pos rfl, if_pos h]
      · rw [if_neg e, if_neg e, mul_zero]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro b _
      by_cases e : T' = T.erase b
      · subst e
        rw [if_pos rfl, if_neg h]
      · rw [if_neg e]
  refine (Finset.sum_congr rfl (fun T' _ => key T')).trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

lemma ii_equiv (S T U : Finset (Fin n)) (c : Fin n) (hS : c ∈ S) (hT : c ∉ T) :
    (c ∈ Uᶜ ∧ (Disjoint S T ∧ S ∪ T = insert c U)) ↔
      (Disjoint (S.erase c) T ∧ S.erase c ∪ T = U) := by
  constructor
  · rintro ⟨hc, hd, hU⟩
    have hc' : c ∉ U := Finset.mem_compl.1 hc
    refine ⟨hd.mono_left (Finset.erase_subset _ _), ?_⟩
    ext x
    have hx' := Finset.ext_iff.1 hU x
    simp only [Finset.mem_union, Finset.mem_insert] at hx'
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases hx : x = c
    · subst hx
      simp [hT, hc']
    · simpa [hx] using hx'
  · rintro ⟨hd, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hT]
    · rw [Finset.disjoint_left] at hd ⊢
      intro x hx hxT
      by_cases hxc : x = c
      · subst hxc
        exact hT hxT
      · exact hd (Finset.mem_erase.2 ⟨hxc, hx⟩) hxT
    · ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = c
      · subst hx
        simp [hS]
      · simp [hx]

lemma iii_equiv (S T U : Finset (Fin n)) (c : Fin n) (hS : c ∉ S) (hT : c ∈ T) :
    (c ∈ Uᶜ ∧ (Disjoint S T ∧ S ∪ T = insert c U)) ↔
      (Disjoint S (T.erase c) ∧ S ∪ T.erase c = U) := by
  constructor
  · rintro ⟨hc, hd, hU⟩
    have hc' : c ∉ U := Finset.mem_compl.1 hc
    refine ⟨hd.mono_right (Finset.erase_subset _ _), ?_⟩
    ext x
    have hx' := Finset.ext_iff.1 hU x
    simp only [Finset.mem_union, Finset.mem_insert] at hx'
    simp only [Finset.mem_union, Finset.mem_erase]
    by_cases hx : x = c
    · subst hx
      simp [hS, hc']
    · simpa [hx] using hx'
  · rintro ⟨hd, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hS]
    · rw [Finset.disjoint_left] at hd ⊢
      intro x hx hxT
      by_cases hxc : x = c
      · subst hxc
        exact hS hx
      · exact hd hx (Finset.mem_erase.2 ⟨hxc, hxT⟩)
    · ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = c
      · subst hx
        simp [hT]
      · simp [hx]

lemma term (S T U : Finset (Fin n)) (c : Fin n) :
    (if c ∈ Uᶜ then (-1 : k) ^ pos U c *
        (if Disjoint S T ∧ S ∪ T = insert c U then (-1 : k) ^ invCount S T else 0) else 0)
    = (if c ∈ S then
        (if Disjoint (S.erase c) T ∧ S.erase c ∪ T = U
          then (-1 : k) ^ invCount (S.erase c) T * (-1) ^ pos S c else 0) else 0) +
      (-1 : k) ^ S.card * (if c ∈ T then
        (if Disjoint S (T.erase c) ∧ S ∪ T.erase c = U
          then (-1 : k) ^ invCount S (T.erase c) * (-1) ^ pos T c else 0) else 0) := by
  rw [ite_nest]
  by_cases hS : c ∈ S
  · by_cases hT : c ∈ T
    · rw [if_pos hS, if_pos hT]
      have nd : ¬ Disjoint S T := fun h => Finset.disjoint_left.1 h hS hT
      rw [if_neg (fun h => nd h.2.1)]
      have hiff : (Disjoint (S.erase c) T ∧ S.erase c ∪ T = U) ↔
          (Disjoint S (T.erase c) ∧ S ∪ T.erase c = U) := by
        have hu : S.erase c ∪ T = S ∪ T.erase c := by
          ext x
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases hx : x = c
          · subst hx
            simp [hS, hT]
          · simp [hx]
        rw [hu]
        refine and_congr ?_ Iff.rfl
        simp only [Finset.disjoint_left, Finset.mem_erase]
        constructor
        · intro h x hx hx'
          exact h ⟨hx'.1, hx⟩ hx'.2
        · intro h x hx hxT
          exact h hx.2 ⟨hx.1, hxT⟩
      by_cases hP : Disjoint (S.erase c) T ∧ S.erase c ∪ T = U
      · rw [if_pos hP, if_pos (hiff.1 hP)]
        have e1 := inv_el S T c hS
        have e2 := inv_er S T c hT
        have e3 := pos_gt' S c hS
        have e : S.card + (invCount S (T.erase c) + pos T c)
            = (invCount (S.erase c) T + pos S c) + 1 + 2 * pos T c := by omega
        have key : (-1 : k) ^ S.card * ((-1) ^ invCount S (T.erase c) * (-1) ^ pos T c)
            = -((-1) ^ invCount (S.erase c) T * (-1) ^ pos S c) := by
          rw [← pow_add, ← pow_add, ← pow_add, e, pow_add, pow_add, pow_mul]
          simp
        rw [key]
        ring
      · rw [if_neg hP, if_neg (fun h => hP (hiff.2 h))]
        simp
    · rw [if_pos hS, if_neg hT, mul_zero, add_zero]
      refine ite_cong _ _ _ _ (ii_equiv S T U c hS hT) ?_
      rintro ⟨hd, rfl⟩
      rw [pos_union _ _ c hd, pos_erase S c hS, inv_el S T c hS, ← pow_add, ← pow_add]
      have e : pos S c + pos T c + (invCount (S.erase c) T + pos T c)
          = (invCount (S.erase c) T + pos S c) + 2 * pos T c := by ring
      rw [e, pow_add, pow_mul]
      simp
  · by_cases hT : c ∈ T
    · rw [if_neg hS, zero_add, if_pos hT, mul_ite, mul_zero]
      refine ite_cong _ _ _ _ (iii_equiv S T U c hS hT) ?_
      rintro ⟨hd, rfl⟩
      rw [pos_union _ _ c hd, pos_erase T c hT, inv_er S T c hT, ← pow_add, ← pow_add,
        ← pow_add]
      have e3 := pos_gt S c hS
      congr 1
      omega
    · rw [if_neg hS, if_neg hT, mul_zero, add_zero]
      apply if_neg
      rintro ⟨_, _, hU⟩
      have hc : c ∈ S ∪ T := by
        rw [hU]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_union.1 hc with h | h
      · exact hS h
      · exact hT h

lemma part3 (S T : Finset (Fin n)) :
    boundary (wedge (basis k S) (basis k T)) =
      wedge (boundary (basis k S)) (basis k T) +
        (-1 : k) ^ S.card • wedge (basis k S) (boundary (basis k T)) := by
  funext U
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wedge_dl, wedge_dr, sum_as_univ S,
    sum_as_univ T, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hL : boundary (wedge (basis k S) (basis k T)) U =
      ∑ c, if c ∈ Uᶜ then (-1 : k) ^ pos U c *
        (if Disjoint S T ∧ S ∪ T = insert c U then (-1 : k) ^ invCount S T else 0) else 0 := by
    rw [← sum_as_univ]
    show ∑ c ∈ Uᶜ, (-1 : k) ^ pos U c * wedge (basis k S) (basis k T) (insert c U) = _
    apply Finset.sum_congr rfl
    intro c _
    rw [wedge_bb]
  rw [hL]
  apply Finset.sum_congr rfl
  intro c _
  exact term S T U c

lemma part1 (x : Finset (Fin n) → k) : boundary (boundary x) = 0 := by
  funext U
  show ∑ a ∈ Uᶜ, (-1 : k) ^ pos U a *
    (∑ b ∈ (insert a U)ᶜ, (-1 : k) ^ pos (insert a U) b * x (insert b (insert a U))) = 0
  have h1 : ∀ a : Fin n, (if a ∈ Uᶜ then (-1 : k) ^ pos U a *
      (∑ b ∈ (insert a U)ᶜ, (-1 : k) ^ pos (insert a U) b * x (insert b (insert a U))) else 0)
      = ∑ b : Fin n, if a ∈ Uᶜ ∧ b ∈ (insert a U)ᶜ then
          (-1 : k) ^ pos U a * ((-1 : k) ^ pos (insert a U) b * x (insert b (insert a U)))
        else 0 := by
    intro a
    by_cases ha : a ∈ Uᶜ
    · rw [if_pos ha, sum_as_univ (insert a U)ᶜ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ (insert a U)ᶜ
      · rw [if_pos hb, if_pos ⟨ha, hb⟩]
      · rw [if_neg hb, mul_zero, if_neg (fun h => hb h.2)]
    · rw [if_neg ha]
      symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun h => ha h.1)]
  rw [sum_as_univ Uᶜ]
  refine (Finset.sum_congr rfl (fun a _ => h1 a)).trans ?_
  rw [← Finset.sum_product']
  apply Finset.sum_ninvolution (fun p => (p.2, p.1))
  · rintro ⟨a, b⟩
    dsimp only
    by_cases hc : a ∈ Uᶜ ∧ b ∈ (insert a U)ᶜ
    · have ha : a ∉ U := Finset.mem_compl.1 hc.1
      have hb' := Finset.mem_compl.1 hc.2
      have hba : b ≠ a := fun e => hb' (Finset.mem_insert.2 (Or.inl e))
      have hb : b ∉ U := fun h => hb' (Finset.mem_insert_of_mem h)
      have hc2 : b ∈ Uᶜ ∧ a ∈ (insert b U)ᶜ :=
        ⟨Finset.mem_compl.2 hb, Finset.mem_compl.2 (by simp [ha, Ne.symm hba])⟩
      rw [if_pos hc, if_pos hc2, Finset.insert_comm a b U]
      rcases lt_or_gt_of_ne hba with h | h
      · rw [posIns_lt hb h, posIns_gt (not_lt.2 h.le), pow_succ]
        ring
      · rw [posIns_lt ha h, posIns_gt (not_lt.2 h.le), pow_succ]
        ring
    · rw [if_neg hc, zero_add]
      apply if_neg
      rintro ⟨hb, ha⟩
      apply hc
      have hb' := Finset.mem_compl.1 hb
      have ha' := Finset.mem_compl.1 ha
      refine ⟨Finset.mem_compl.2 (fun h => ha' (Finset.mem_insert_of_mem h)),
        Finset.mem_compl.2 ?_⟩
      intro h
      rcases Finset.mem_insert.1 h with e | e
      · exact ha' (Finset.mem_insert.2 (Or.inl e.symm))
      · exact hb' e
  · rintro ⟨a, b⟩ hne heq
    have hab : b = a := (Prod.mk.inj heq).1
    apply hne
    subst hab
    apply if_neg
    rintro ⟨_, hb⟩
    exact Finset.mem_compl.1 hb (Finset.mem_insert_self _ _)
  · intro p
    simp
  · rintro ⟨a, b⟩
    rfl

end OMA.P_mo_79443

/-- `∂∂ = 0` by the swap involution on pairs; the basis formula by reindexing; the Leibniz rule termwise in the removed element `c`, split by whether `c ∈ S`, `c ∈ T`, with the signs compared via inversion counts. -/
theorem OMA.solution : type_of% @OMA.S_mo_79443.main := by
  intro k _ n x S T
  exact ⟨OMA.P_mo_79443.part1 x, fun U => OMA.P_mo_79443.bb S U, OMA.P_mo_79443.part3 S T⟩
