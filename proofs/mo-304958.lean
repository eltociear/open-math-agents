import OMAStatements.S_mo_304958
import Mathlib

open OMA.S_mo_304958 in
/-- Direct order-theoretic verification of each clause using Galois-connection and Heyting-implication lemmas. -/
theorem OMA.solution : type_of% @OMA.S_mo_304958.main := by
  intro D _
  -- part 5 as a reusable lemma
  have p5 : ∀ f g : D → D, GaloisConnection f g →
      (IsCartesianMonad (g ∘ f) ↔ (∀ x, g (f x) = x)) ∧
      ((∀ x, g (f x) = x) ↔ (∀ x y, f x ≤ f y ↔ x ≤ y)) := by
    intro f g hfg
    refine ⟨⟨fun h x => ?_, fun h => ?_⟩, ⟨fun h x y => ?_, fun h x => ?_⟩⟩
    · have hx : x ≤ g (f x) := hfg.le_u_l x
      have := h.2.2.1 x (g (f x)) hx
      simp only [Function.comp] at this
      rw [inf_idem] at this
      exact this.symm
    · have hid : g ∘ f = id := funext h
      rw [hid]
      refine ⟨⟨monotone_id, fun x => le_rfl, fun x => le_rfl⟩, fun x y => rfl,
        fun x y hxy => ?_, fun x y hxy => ?_⟩
      · simp [inf_eq_right.mpr hxy]
      · simp [inf_eq_right.mpr hxy]
    · rw [hfg, h]
    · apply le_antisymm
      · have := (h (g (f x)) x).mp (hfg.l_u_le (f x))
        exact this
      · exact hfg.le_u_l x
  refine ⟨?_, ?_, ?_, ?_, p5, ?_⟩
  · intro b a hba
    constructor
    · intro h
      have := h.2.1 ⊤
      exact top_le_iff.mp (le_trans this inf_le_left)
    · rintro rfl
      refine ⟨fun x y hxy => ?_, fun x => ?_, fun x => ?_⟩
      · simp only [polyFunctor, top_inf_eq]
        exact himp_le_himp_left hxy
      · simp only [polyFunctor, top_inf_eq]
        exact le_himp
      · simp [polyFunctor, himp_idem]
  · intro f g hf hfg
    refine ⟨⟨fun x y hxy => hfg.monotone_u (hfg.monotone_l hxy), fun x => hfg.le_u_l x,
      fun x => ?_⟩, fun x y => ?_⟩
    · simp only [Function.comp]
      exact hfg.monotone_u (hfg.l_u_le (f x))
    · simp only [Function.comp]
      rw [hf, hfg.u_inf]
  · intro f g b hfg
    constructor
    · constructor
      · intro h x y
        rw [hfg, h, polyFunctor, top_inf_eq, le_himp_iff]
      · intro h x
        apply le_antisymm
        · rw [polyFunctor, top_inf_eq, le_himp_iff, ← h]
          exact hfg.l_u_le (f x)
        · rw [← hfg, h, polyFunctor, top_inf_eq]
          exact himp_inf_le
    · constructor
      · intro h
        refine ⟨fun x => le_antisymm ((h _ _).mpr ?_) ((h _ _).mpr ?_), fun x y hx hy hxy => ?_⟩
        · exact le_rfl
        · exact le_trans (inf_le_left (b := b)) inf_le_left
        · have := (h y x).mp hxy
          rwa [inf_eq_left.mpr hx] at this
      · rintro ⟨h1, h2⟩ x y
        rw [h1 y, h1 x]
        constructor
        · intro hle
          exact le_trans (h2 _ _ inf_le_right inf_le_right hle) inf_le_left
        · intro hle
          apply hfg.monotone_l
          exact le_inf hle inf_le_right
  · intro b
    have gc : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) := by
      intro x y
      simp only [le_himp_iff, inf_comm]
    have eq : ∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
      intro x
      simp [polyFunctor, himp_inf_distrib]
    refine ⟨⟨fun x y => ?_, fun x y => ?_, _, gc⟩, ⟨_, gc, b, ⊤, le_top, eq⟩, gc, eq⟩
    · beta_reduce; exact inf_inf_distrib_left ..
    · beta_reduce; exact inf_sup_left ..
  · rintro ⟨b, hb⟩
    have gc : GaloisConnection (fun x => b ⊓ x) (fun y => b ⇨ y) := by
      intro x y
      simp only [le_himp_iff, inf_comm]
    have eq : ∀ x, (b ⇨ (b ⊓ x)) = polyFunctor b ⊤ x := by
      intro x
      simp [polyFunctor, himp_inf_distrib]
    refine ⟨fun x => b ⊓ x, ⟨fun x y => ?_, fun x y => ?_, _, gc⟩, ⟨_, gc, b, ⊤, le_top, eq⟩, ?_⟩
    · beta_reduce; exact inf_inf_distrib_left ..
    · beta_reduce; exact inf_sup_left ..
    · intro g hg hc
      have h1 := (p5 _ g hg).1.mp hc
      have h2 := ((p5 _ g hg).2.mp h1 ⊤ b).mp (by simp)
      exact hb (top_le_iff.mp h2)
