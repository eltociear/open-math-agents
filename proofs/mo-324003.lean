import OMAStatements.S_mo_324003

namespace OMA.P_mo_324003
open OMA.S_mo_324003
variable {G : Type} [Group G]

lemma hasWord_zero (S : Finset G) (g : G) : HasWord S 0 g ↔ g = 1 := by
  constructor
  · rintro ⟨w, hw, -, rfl⟩
    rw [List.length_eq_zero_iff] at hw
    simp [hw]
  · rintro rfl
    exact ⟨[], rfl, by simp, rfl⟩

lemma hasWord_succ (S : Finset G) (m : ℕ) (g : G) :
    HasWord S (m + 1) g ↔ ∃ s ∈ S, ∃ g', HasWord S m g' ∧ s * g' = g := by
  constructor
  · rintro ⟨w, hw, hS, rfl⟩
    cases w with
    | nil => simp at hw
    | cons s w =>
      exact ⟨s, hS s (by simp), w.prod,
        ⟨w, by simpa using hw, fun x hx => hS x (by simp [hx]), rfl⟩, by simp⟩
  · rintro ⟨s, hs, g', ⟨w, hw, hS, rfl⟩, rfl⟩
    refine ⟨s :: w, by simp [hw], ?_, by simp⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    exacts [hs, hS x hx]

variable [DecidableEq G]

lemma mem_reached (S : Finset G) (n : ℕ) (g : G) :
    g ∈ reached S n ↔ ∃ m ≤ n, HasWord S m g := by
  induction n generalizing g with
  | zero =>
    simp only [reached, Finset.mem_singleton, Nat.le_zero, exists_eq_left, hasWord_zero]
  | succ n ih =>
    simp only [reached, extend, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro (⟨m, hm, h⟩ | ⟨s, hs, g', ⟨m, hm, h⟩, rfl⟩)
      · exact ⟨m, by omega, h⟩
      · exact ⟨m + 1, by omega, (hasWord_succ S m _).2 ⟨s, hs, g', h, rfl⟩⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_or_ge m (n + 1) with h1 | h1
      · exact Or.inl ⟨m, by omega, h⟩
      · obtain rfl : m = n + 1 := by omega
        obtain ⟨s, hs, g', h', rfl⟩ := (hasWord_succ S n g).1 h
        exact Or.inr ⟨s, hs, g', ⟨n, le_rfl, h'⟩, rfl⟩

lemma reached_mono (S : Finset G) (n : ℕ) : reached S n ⊆ reached S (n + 1) :=
  fun _ hg => Finset.mem_union_left _ hg

lemma stable (S : Finset G) (j : ℕ) (h : reached S (j + 1) = reached S j) :
    ∀ i, reached S (j + i) = reached S j := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show j + (i + 1) = (j + i) + 1 by omega]
    show extend S (reached S (j + i)) = reached S j
    rw [ih]
    exact h

lemma card_ge (S : Finset G) : ∀ n, (∀ j < n, reached S j ≠ reached S (j + 1)) →
    n + 1 ≤ (reached S n).card := by
  intro n
  induction n with
  | zero => intro _; simp [reached]
  | succ n ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 : (reached S n).card < (reached S (n + 1)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨reached_mono S n, h n (by omega)⟩)
    omega

end OMA.P_mo_324003

open OMA.S_mo_324003 OMA.P_mo_324003

/-- `reached S n` is exactly the set of elements with a word of length ≤ n, so new elements at step n
are those of shortest length n; the reached sets strictly grow until they stabilize, so they stop
growing before step `|G|`. -/
theorem OMA.solution : type_of% @OMA.S_mo_324003.main := by
  intro G _ _ _ S n
  have key : countNew S n = growth S n := by
    unfold growth
    cases n with
    | zero =>
      simp only [countNew, reached]
      congr 1
      ext g
      simp [hasWord_zero]
    | succ k =>
      simp only [countNew]
      congr 1
      ext g
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, mem_reached]
      constructor
      · rintro ⟨⟨m, hm, h⟩, h2⟩
        have : m = k + 1 := by
          by_contra hne
          exact h2 ⟨m, by omega, h⟩
        subst this
        exact ⟨h, fun m' hm' h' => h2 ⟨m', by omega, h'⟩⟩
      · rintro ⟨h, h2⟩
        exact ⟨⟨k + 1, le_rfl, h⟩, fun ⟨m, hm, h'⟩ => h2 m (by omega) h'⟩
  refine ⟨key, fun hn => ?_⟩
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨1⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [countNew]
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  by_contra hns
  have hall : ∀ j < k + 1, reached S j ≠ reached S (j + 1) := by
    intro j hj heq
    apply hns
    have h1 := stable S j heq.symm (k - j)
    have h2 := stable S j heq.symm (k + 1 - j)
    rw [show j + (k - j) = k by omega] at h1
    rw [show j + (k + 1 - j) = k + 1 by omega] at h2
    rw [h1, h2]
  have h3 := card_ge S (k + 1) hall
  have h4 := Finset.card_le_univ (reached S (k + 1))
  omega
