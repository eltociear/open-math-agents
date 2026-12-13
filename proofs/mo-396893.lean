import OMAStatements.S_mo_396893
import Mathlib

/-- Each W γ is the image of a countable type, the countable ordinals are uncountable, and an injective code landing in W ω₁ would contradict this. -/
theorem OMA.solution : type_of% @OMA.S_mo_396893.main := by
  intro Prog _ evWrite
  intro ω₁ W
  have hW : ∀ γ : Ordinal.{0}, (W γ).Countable := by
    intro γ
    have hsub : W γ ⊆ Set.range (fun p : Prog => (evWrite p γ).getD (fun _ => false)) := by
      rintro x ⟨p, hp⟩
      exact ⟨p, by simp [hp]⟩
    exact (Set.countable_range _).mono hsub
  have hunc : ¬ Countable (Set.Iio ω₁) := by
    intro hc
    have h1 : Cardinal.mk (Set.Iio ω₁) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hc
    rw [Cardinal.mk_Iio_ordinal] at h1
    have h2 : ω₁.card = Cardinal.aleph 1 := Cardinal.card_ord _
    rw [h2] at h1
    have h3 : (Cardinal.aleph 1 : Cardinal.{0}) ≤ Cardinal.aleph0 := Cardinal.lift_le_aleph0.1 h1
    exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_aleph_one)
  refine ⟨hW, hunc, ?_⟩
  intro code hinj hcode
  by_contra hcon
  push_neg at hcon
  apply hunc
  have hsub : Set.range code ⊆ W ω₁ := by
    rintro _ ⟨β, rfl⟩
    obtain ⟨α, hα, hmem⟩ := hcode β
    exact hcon α (code β) hα hmem
  have hcr : (Set.range code).Countable := (hW ω₁).mono hsub
  have hcs : Countable (Set.range code) := hcr.to_subtype
  exact Function.Injective.countable (f := Set.rangeFactorization code)
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
