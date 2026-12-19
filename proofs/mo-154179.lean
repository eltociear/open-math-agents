import OMAStatements.S_mo_154179
import Mathlib
open MvPolynomial Cardinal

/-- span(range graph a) = V since a ∈ V; X_none - Σ c_i X_i separates graph ideals; cardinality via injectivity (lower) and Noetherianity of the polynomial ring (upper). -/
theorem OMA.solution : type_of% @OMA.S_mo_154179.main := by
  intro k A _ _ _ n x hsurj hne V graph ideal
  have hspan : ∀ a : V, Submodule.span k (Set.range (graph a)) = V := by
    intro a
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      cases i with
      | none => exact a.2
      | some i => exact Submodule.subset_span ⟨i, rfl⟩
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
  have hval : ∀ (a : V) (c : Fin (n + 1) → k),
      aeval (R := k) (graph a) (X none - ∑ i, C (c i) * X (some i)) = (a : A) - ∑ i, c i • x i := by
    intro a c
    simp [graph, Algebra.smul_def]
  have hinj : Function.Injective ideal := by
    intro a b h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp a.2
    have ha : (X none - ∑ i, C (c i) * X (some i)) ∈ ideal a := by
      show _ ∈ RingHom.ker _
      rw [RingHom.mem_ker]
      rw [hval, hc, sub_self]
    rw [h] at ha
    have hb : aeval (R := k) (graph b) (X none - ∑ i, C (c i) * X (some i)) = 0 := ha
    rw [hval, hc, sub_eq_zero] at hb
    exact Subtype.ext hb.symm
  refine ⟨fun a => ⟨?_, fun d => ⟨by rw [hspan a], by rw [hspan a]⟩⟩, hinj, ?_⟩
  · intro y
    obtain ⟨p, rfl⟩ := hsurj y
    exact ⟨rename some p, by rw [aeval_rename]; rfl⟩
  · intro hk S hS
    apply le_antisymm
    · have h1 : #S ≤ #(Ideal (MvPolynomial (Option (Fin (n + 1))) k)) := mk_set_le S
      have h2 : #(Ideal (MvPolynomial (Option (Fin (n + 1))) k)) ≤
          #(Finset (MvPolynomial (Option (Fin (n + 1))) k)) := by
        apply mk_le_of_surjective (f := fun s : Finset (MvPolynomial (Option (Fin (n + 1))) k) =>
          Ideal.span (s : Set (MvPolynomial (Option (Fin (n + 1))) k)))
        intro I
        obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
        exact ⟨s, hs⟩
      have h3 : #(Finset (MvPolynomial (Option (Fin (n + 1))) k)) =
          #(MvPolynomial (Option (Fin (n + 1))) k) := mk_finset_of_infinite _
      have h4 : #(MvPolynomial (Option (Fin (n + 1))) k) ≤ #k := by
        refine MvPolynomial.cardinalMk_le_max.trans ?_
        have hk0 : ℵ₀ ≤ #k := aleph0_le_mk k
        have hs : #(Option (Fin (n + 1))) ≤ #k := (lt_aleph0_of_finite _).le.trans hk0
        exact sup_le (sup_le le_rfl hs) hk0
      rw [h3] at h2
      exact h1.trans (h2.trans h4)
    · obtain ⟨j, hj⟩ := hne
      have h1 : #k ≤ #V := by
        apply mk_le_of_injective (f := fun c : k => (⟨c • x j,
          Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)⟩ : V))
        intro c d h
        exact smul_left_injective k hj (congrArg Subtype.val h)
      have h2 : #V ≤ #S := by
        apply mk_le_of_injective (f := fun a : V => (⟨ideal a, hS ⟨a, rfl⟩⟩ : S))
        intro a b h
        exact hinj (congrArg Subtype.val h)
      exact h1.trans h2
