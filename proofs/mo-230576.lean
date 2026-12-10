import OMAStatements.S_mo_230576
import Mathlib

open OMA.S_mo_230576 in
/-- Elementary ideal arguments: `(· ≤ b)` is a relative ideal, ideals are relative ideals over the terminal map, ideals pull back along composition, surjectivity collapses `sSup I`, and finite frames have `sSup I ∈ I`. -/
theorem OMA.solution : type_of% @OMA.S_mo_230576.main := by
  have leIdeal : ∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (b : L),
      IsRelIdeal f (fun a => FL.le a b) := by
    intro M L FM FL f b
    refine ⟨⟨FL.bot_le b, fun h hb => FL.le_trans h hb, fun ha hb => FL.sup_le ha hb⟩,
      fun x S hS => ?_⟩
    rw [FL.inf_sSup_eq]
    apply FL.sSup_le
    rintro z ⟨s, ⟨u, hu, rfl⟩, rfl⟩
    exact hS u hu
  have relLe : ∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (a b : L),
      RelWayBelow f a b → FL.le a b := by
    intro M L FM FL f a b h
    exact h _ (leIdeal f b) (FL.le_sSup (FL.le_refl b))
  have wbRel : ∀ {M L : Type} {FM : Frame M} {FL : Frame L} (f : FrameHom FM FL) (a b : L),
      WayBelow FL a b → RelWayBelow f a b := fun f a b h I hI hb => h I hI.1 hb
  have termRel : ∀ {L : Type} (FL : Frame L) (I : L → Prop), IsIdeal FL I →
      IsRelIdeal (terminalHom FL) I := by
    intro L FL I hI
    refine ⟨hI, fun x S hS => ?_⟩
    by_cases h : ∃ u, S u ∧ u
    · obtain ⟨u, hu, hu'⟩ := h
      apply hI.2.1 _ (hS u hu)
      refine FL.le_inf (FL.inf_le_left _ _) (FL.le_trans (FL.le_top _) ?_)
      show FL.le FL.top (FL.sSup (fun y => u ∧ y = FL.top))
      exact FL.le_sSup ⟨hu', rfl⟩
    · push Not at h
      apply hI.2.1 _ hI.1
      apply FL.le_trans (FL.inf_le_right _ _)
      apply FL.sSup_le
      rintro y ⟨u, hu, rfl⟩
      show FL.le (FL.sSup (fun y => u ∧ y = FL.top)) FL.bot
      apply FL.sSup_le
      rintro z ⟨hu', rfl⟩
      exact absurd hu' (h u hu)
  have wbLe : ∀ {L : Type} (FL : Frame L) (a b : L), WayBelow FL a b → FL.le a b :=
    fun FL a b h => relLe (terminalHom FL) a b (wbRel _ a b h)
  refine ⟨?_, wbRel, ?_, ?_, ?_, ?_⟩
  · intro M L FM FL f
    refine ⟨relLe f, ?_, fun b I hI _ => hI.1.1, ?_, ?_⟩
    · intro a' a b b' ha h hb I hI hI'
      exact hI.1.2.1 ha (h I hI (FL.le_trans hb hI'))
    · intro a₁ a₂ b h₁ h₂ I hI hb
      exact hI.1.2.2 (h₁ I hI hb) (h₂ I hI hb)
    · intro x b S hS I hI hb
      rw [f.map_sSup]
      exact hI.2 x S (fun u hu => hS u hu I hI hb)
  · intro L FL
    have hiff : ∀ a b, RelWayBelow (terminalHom FL) a b ↔ WayBelow FL a b := by
      intro a b
      exact ⟨fun h I hI hb => h I (termRel FL I hI) hb, wbRel _ a b⟩
    refine ⟨hiff, ?_⟩
    have e : ∀ b, (fun a => RelWayBelow (terminalHom FL) a b) = (fun a => WayBelow FL a b) :=
      fun b => funext fun a => propext (hiff a b)
    unfold IsRelLocallyCompact IsLocallyCompact
    simp only [e]
  · intro N M L FN FM FL f g a b h I hI hb
    apply h I _ hb
    refine ⟨hI.1, fun x S hS => ?_⟩
    have := hI.2 x (fun v => ∃ u, S u ∧ v = g.toFun u) (by
      rintro v ⟨u, hu, rfl⟩
      exact hS u hu)
    have e : (fun y => ∃ u, S u ∧ y = (compHom f g).toFun u) =
        (fun y => ∃ v, (∃ u, S u ∧ v = g.toFun u) ∧ y = f.toFun v) := by
      funext y
      apply propext
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
    rw [e]
    exact this
  · intro M L FM FL f hsurj
    have hxx : ∀ x : L, RelWayBelow f x x := by
      intro x I hI hx
      have key := hI.2 x (fun u => I (f.toFun u)) (fun u hu => hI.1.2.1 (FL.inf_le_right _ _) hu)
      have e : (fun y => ∃ u, I (f.toFun u) ∧ y = f.toFun u) = I := by
        funext y
        apply propext
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact hu
        · intro hy
          obtain ⟨u, rfl⟩ := hsurj y
          exact ⟨u, hy, rfl⟩
      rw [e] at key
      have hx' : FL.inf x (FL.sSup I) = x :=
        FL.le_antisymm (FL.inf_le_left _ _) (FL.le_inf (FL.le_refl x) hx)
      rw [hx'] at key
      exact key
    refine ⟨hxx, fun b => FL.le_antisymm (FL.le_sSup (hxx b)) (FL.sSup_le fun a ha => relLe f a b ha)⟩
  · intro M L FM FL f ⟨elems, helems⟩
    have hwb : ∀ x : L, WayBelow FL x x := by
      intro x I hI hx
      have aux : ∀ l : List L, ∃ j, I j ∧ ∀ a ∈ l, I a → FL.le a j := by
        intro l
        induction l with
        | nil => exact ⟨FL.bot, hI.1, fun a ha => by simp at ha⟩
        | cons a l ih =>
          obtain ⟨j, hj, hle⟩ := ih
          by_cases ha : I a
          · refine ⟨FL.sup a j, hI.2.2 ha hj, fun c hc hIc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact FL.le_sup_left _ _
            · exact FL.le_trans (hle c hc hIc) (FL.le_sup_right _ _)
          · refine ⟨j, hj, fun c hc hIc => ?_⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact absurd hIc ha
            · exact hle c hc hIc
      obtain ⟨j, hj, hle⟩ := aux elems
      exact hI.2.1 (FL.le_trans hx (FL.sSup_le fun a ha => hle a (helems a) ha)) hj
    refine ⟨hwb, fun b => FL.le_antisymm (FL.le_sSup (hwb b)) (FL.sSup_le fun a ha => wbLe FL a b ha),
      fun b => FL.le_antisymm (FL.le_sSup (wbRel f b b (hwb b)))
        (FL.sSup_le fun a ha => relLe f a b ha)⟩
