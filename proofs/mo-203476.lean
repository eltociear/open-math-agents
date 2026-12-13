import OMAStatements.S_mo_203476
import Mathlib

namespace OMA.P_mo_203476
open OMA.S_mo_203476

variable {A B : Type}

lemma crit_symm (R : A → B → Prop) (X : Finset A) (Y : Finset B) :
    critical (flip R) Y X ↔ critical R X Y := by
  unfold critical
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩

lemma cover_symm {R : A → B → Prop} {S : Finset A} {T : Finset B} (h : cover R S T) :
    cover (flip R) T S :=
  fun Y X hc => (h X Y ((crit_symm R X Y).1 hc)).symm

lemma oneOf (R : A → B → Prop) (S : Finset A) (T : Finset B) (hc : cover R S T)
    (X : Finset A) (hX : ∀ a ∈ X, a ∉ S) (h2 : 2 ≤ X.card) : ∃ b, one R X b := by
  by_contra hno
  push Not at hno
  have hcrit : critical R X ∅ := by
    refine ⟨Or.inl (Finset.card_pos.1 (by omega)), ?_, ?_⟩
    · rintro a ha (⟨h1, _⟩ | ⟨h0, _⟩)
      · omega
      · rw [h0] at h2
        simp at h2
    · rintro b hb (⟨h1, _⟩ | ⟨_, h⟩)
      · simp at h1
      · exact hno b h
  rcases hc X ∅ hcrit with ⟨a, ha, haS⟩ | ⟨b, hb, _⟩
  · exact hX a ha haS
  · exact Finset.notMem_empty b hb

lemma half [Fintype A] [DecidableEq A] (R : A → B → Prop) (S : Finset A) (T : Finset B)
    (hc : cover R S T) (k : ℕ) (hk : k + 1 ≤ Sᶜ.card) : ∃ U, peel R U ∧ k ≤ U.card := by
  classical
  refine ⟨Sᶜ.filter (fun a => ∃ b, R a b), ?_, ?_⟩
  · intro X hXU hXne
    have hXS : ∀ a ∈ X, a ∉ S := fun a ha =>
      Finset.mem_compl.1 (Finset.mem_filter.1 (hXU ha)).1
    by_cases h2 : 2 ≤ X.card
    · exact oneOf R S T hc X hXS h2
    · have h1 : X.card = 1 := by
        have := Finset.card_pos.2 hXne
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
      obtain ⟨b, hb⟩ := (Finset.mem_filter.1 (hXU (Finset.mem_singleton_self a))).2
      exact ⟨b, a, Finset.mem_singleton_self a, hb, fun z hz _ => Finset.mem_singleton.1 hz⟩
  · have hz : (Sᶜ.filter (fun a => ¬ ∃ b, R a b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha a' ha'
      by_contra hne
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 ha'
      obtain ⟨b, z, hz, hR, _⟩ := oneOf R S T hc {a, a'} (by
        intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact Finset.mem_compl.1 ha1
        · rw [Finset.mem_singleton.1 h]; exact Finset.mem_compl.1 hb1)
        (by rw [Finset.card_pair hne])
      rcases Finset.mem_insert.1 hz with h | h
      · rw [h] at hR
        exact ha2 ⟨b, hR⟩
      · rw [Finset.mem_singleton.1 h] at hR
        exact hb2 ⟨b, hR⟩
    have := Finset.card_filter_add_card_filter_not (s := Sᶜ) (fun a => ∃ b, R a b)
    omega

lemma back [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (R : A → B → Prop)
    (hpA : padded R) (hpB : padded (flip R)) (U : Finset A) (hU : peel R U) (k : ℕ)
    (hk : k ≤ U.card) :
    ∃ S T, cover R S T ∧ S.card + T.card + k + 2 ≤ Fintype.card A + Fintype.card B := by
  obtain ⟨a0, a0', hne, hz, hz'⟩ := hpA
  obtain ⟨b0, b0', hbne, hbz, hbz'⟩ := hpB
  have ha0U : a0 ∉ U := by
    intro h
    obtain ⟨b, a, ha, hR, _⟩ :=
      hU {a0} (Finset.singleton_subset_iff.2 h) (Finset.singleton_nonempty a0)
    rw [Finset.mem_singleton.1 ha] at hR
    exact hz b hR
  refine ⟨(insert a0 U)ᶜ, {b0}ᶜ, ?_, ?_⟩
  · rintro X Y ⟨hne', h2, h3⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hX, hY⟩ := hnot
    have hX' : ∀ a ∈ X, a = a0 ∨ a ∈ U := fun a ha => by
      have := hX a ha
      rw [Finset.mem_compl, not_not, Finset.mem_insert] at this
      exact this
    have hY' : ∀ b ∈ Y, b = b0 := fun b hb => by
      have := hY b hb
      simpa using this
    by_cases hYe : Y = ∅
    · subst hYe
      have hXne : X.Nonempty := by
        rcases hne' with h | h
        · exact h
        · simp at h
      have hno : ∀ b, ¬ one R X b := fun b hb =>
        h3 b (Finset.notMem_empty b) (Or.inr ⟨rfl, hb⟩)
      by_cases hX1 : (X.erase a0).Nonempty
      · obtain ⟨b, a, ha, hR, huniq⟩ := hU (X.erase a0) (by
          intro z hz
          rcases hX' z (Finset.mem_of_mem_erase hz) with h | h
          · exact absurd h (Finset.ne_of_mem_erase hz)
          · exact h) hX1
        exact hno b ⟨a, Finset.mem_of_mem_erase ha, hR, fun z hzX hzR =>
          huniq z (Finset.mem_erase.2 ⟨fun e => hz b (e ▸ hzR), hzX⟩) hzR⟩
      · have hXeq : X = {a0} := by
          rw [Finset.not_nonempty_iff_eq_empty] at hX1
          apply Finset.eq_singleton_iff_unique_mem.2
          obtain ⟨x, hx⟩ := hXne
          have hall : ∀ z ∈ X, z = a0 := by
            intro z hz
            by_contra hza
            have : z ∈ X.erase a0 := Finset.mem_erase.2 ⟨hza, hz⟩
            rw [hX1] at this
            exact Finset.notMem_empty _ this
          exact ⟨hall x hx ▸ hx, hall⟩
        apply h2 a0' (by rw [hXeq]; simp [hne.symm])
        exact Or.inl ⟨by rw [hXeq]; simp, fun b hb => absurd hb (Finset.notMem_empty b)⟩
    · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.2 hYe
      have hYeq : Y = {b0} := Finset.eq_singleton_iff_unique_mem.2
        ⟨by obtain ⟨y, hy⟩ := hYne; exact hY' y hy ▸ hy, hY'⟩
      apply h3 b0' (by rw [hYeq]; simp [hbne.symm])
      exact Or.inl ⟨by rw [hYeq]; simp, fun a _ => hbz' a⟩
  · have h1 := Finset.card_add_card_compl (insert a0 U)
    have h2 := Finset.card_add_card_compl ({b0} : Finset B)
    rw [Finset.card_insert_of_notMem ha0U] at h1
    rw [Finset.card_singleton] at h2
    omega

end OMA.P_mo_203476

/-- A cover's complement has a side of size ≤ 1 (two 2-sets are critical); on the other side every ≥2-subset has a uniquely-seen vertex, so dropping the at most one isolated vertex gives a peelable set; conversely complement a peelable set plus one isolated vertex and a single opposite vertex. -/
theorem OMA.solution : type_of% @OMA.S_mo_203476.main := by
  classical
  intro A B _ _ R hA hB k
  constructor
  · rintro ⟨S, T, hc, hcard⟩
    have hS := Finset.card_add_card_compl S
    have hT := Finset.card_add_card_compl T
    by_cases hU : 2 ≤ Sᶜ.card
    · by_cases hW : 2 ≤ Tᶜ.card
      · exfalso
        obtain ⟨X, hXs, hX2⟩ := Finset.exists_subset_card_eq hU
        obtain ⟨Y, hYs, hY2⟩ := Finset.exists_subset_card_eq hW
        have hcrit : OMA.S_mo_203476.critical R X Y := by
          refine ⟨Or.inl (Finset.card_pos.1 (by omega)), ?_, ?_⟩
          · rintro a ha (⟨h1, _⟩ | ⟨h0, _⟩)
            · omega
            · rw [h0] at hX2
              simp at hX2
          · rintro b hb (⟨h1, _⟩ | ⟨h0, _⟩)
            · omega
            · rw [h0] at hY2
              simp at hY2
        rcases hc X Y hcrit with ⟨a, ha, haS⟩ | ⟨b, hb, hbT⟩
        · exact Finset.mem_compl.1 (hXs ha) haS
        · exact Finset.mem_compl.1 (hYs hb) hbT
      · left
        exact OMA.P_mo_203476.half R S T hc k (by omega)
    · right
      exact OMA.P_mo_203476.half (flip R) T S (OMA.P_mo_203476.cover_symm hc) k (by omega)
  · rintro (⟨U, hU, hk⟩ | ⟨W, hW, hk⟩)
    · exact OMA.P_mo_203476.back R hA hB U hU k hk
    · obtain ⟨T, S, hc, hcard⟩ := OMA.P_mo_203476.back (flip R) hB hA W hW k hk
      exact ⟨S, T, OMA.P_mo_203476.cover_symm hc, by omega⟩
