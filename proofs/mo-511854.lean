import OMAStatements.S_mo_511854
/-! Sections with a common retraction are monic so their equalizer is their pullback (closed immersions base change to proper maps); the sections at 1 and 0 never agree on points, so the zero scheme is empty and every push forward class is 0 ≠ 1. -/

namespace OMA.P_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_511854

theorem zero_empty : IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) := by
  constructor
  intro x
  change ↥(equalizer (constantSection 1) (constantSection 0)) at x
  have h := congrArg (fun f => f x) (equalizer.condition (constantSection 1) (constantSection 0))
  have hs : ∀ (a : ℚ) (p : point), constantSection a p =
      PrimeSpectrum.comap (CommRingCat.ofHom (Polynomial.evalRingHom a)).hom p :=
    fun a p => Spec.map_apply _ _
  simp only at h
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hs, hs] at h
  set y := (equalizer.ι (constantSection 1) (constantSection 0)) x
  have h1 : (Polynomial.X - 1 : Polynomial ℚ) ∈
      (PrimeSpectrum.comap (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ))).hom y).asIdeal := by
    change _ ∈ Ideal.comap _ y.asIdeal
    rw [Ideal.mem_comap]
    simp
  rw [h] at h1
  change _ ∈ Ideal.comap _ y.asIdeal at h1
  rw [Ideal.mem_comap] at h1
  simp at h1
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 (by simp))

end OMA.P_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Equalizer of sections with a common retraction is their pullback; the zero scheme of 1 vs 0 is empty. -/
theorem OMA.solution : type_of% @OMA.S_mo_511854.main := by
  refine ⟨?_, ?_, OMA.P_mo_511854.zero_empty, ?_⟩
  · intro X E π s z hs hz
    have heq : ∀ {W : Scheme} (a b : W ⟶ X), a ≫ z = b ≫ s → a = b := by
      intro W a b h
      have := congrArg (· ≫ π) h
      simpa [Category.assoc, hs, hz] using this
    have hpb : IsPullback (OMA.S_mo_511854.zeroInclusion s z)
        (OMA.S_mo_511854.zeroInclusion s z) z s := by
      refine IsPullback.of_isLimit' ⟨(equalizer.condition s z).symm⟩
        (PullbackCone.IsLimit.mk _ (fun c => equalizer.lift c.fst ?_) ?_ ?_ ?_)
      · rw [heq c.fst c.snd c.condition]
        exact (heq c.fst c.snd c.condition ▸ c.condition).symm
      · intro c
        exact equalizer.lift_ι _ _
      · intro c
        exact (equalizer.lift_ι _ _).trans (heq c.fst c.snd c.condition)
      · intro c m h1 _
        apply equalizer.hom_ext
        rw [equalizer.lift_ι]
        exact h1
    refine ⟨hpb, fun hzc => ?_⟩
    have : IsClosedImmersion (OMA.S_mo_511854.zeroInclusion s z) :=
      MorphismProperty.of_isPullback hpb hzc
    infer_instance
  · intro a
    show Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (CommRingCat.of ℚ))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  · intro A _ flatPull push ⟨β, hβ⟩
    have := OMA.P_mo_511854.zero_empty
    rw [Subsingleton.elim β 0, map_zero] at hβ
    simp at hβ
