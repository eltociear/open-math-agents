import OMAStatements.S_mo_335719
import Mathlib

namespace OMA.P_mo_335719
open OMA.S_mo_335719

theorem series_iso (H : FiniteLengthHeart) {M M' : H.Obj} {l : List H.Obj}
    (h : CompSeries H M l) (e : H.Iso M M') : CompSeries H M' l := by
  cases h with
  | nil hz => exact CompSeries.nil (H.isZero_iso e hz)
  | cons hS hses hA => exact CompSeries.cons hS (H.ses_iso (H.iso_refl _) e (H.iso_refl _) hses) hA

theorem simple_iso (H : FiniteLengthHeart) {S S' : H.Obj} (hS : IsSimple H S) (e : H.Iso S S') :
    IsSimple H S' := by
  refine ⟨fun hz => hS.1 (H.isZero_iso (H.iso_symm e) hz), fun A C hses => ?_⟩
  exact hS.2 A C (H.ses_iso (H.iso_refl _) (H.iso_symm e) (H.iso_refl _) hses)

theorem series_simple (H : FiniteLengthHeart) {M : H.Obj} {l : List H.Obj}
    (h : CompSeries H M l) : ∀ S, List.Mem S l → IsSimple H S := by
  induction h with
  | nil => intro S hS; cases hS
  | cons hS _ _ ih =>
    intro S' hm
    cases hm with
    | head => exact hS
    | tail _ h => exact ih S' h

theorem subquot_simple (D : PerverseDerived) {K : D.DObj} {S : D.heart.Obj}
    (h : IsPervSubquot D K S) : IsSimple D.heart S := by
  obtain ⟨k, l, hl, S', hm, e⟩ := h
  exact simple_iso _ (series_simple _ hl S' hm) e

section Res
variable {DX DU : PerverseDerived} (R : OpenRestriction DX DU)

theorem res_zero {M : DX.heart.Obj} (h : DX.heart.IsZero M) : DU.heart.IsZero (R.jStar M) :=
  (R.zero_iff_supp M).mpr (R.supp_of_zero M h)

theorem res_simple {S : DX.heart.Obj} (hS : IsSimple DX.heart S)
    (hns : ¬ R.SupportedOnComplement S) : IsSimple DU.heart (R.jStar S) := by
  refine ⟨fun hz => hns ((R.zero_iff_supp S).mp hz), fun A' C' hses => ?_⟩
  obtain ⟨A, C, hses', eA, eC⟩ := R.lift_ses S A' C' hses
  rcases hS.2 A C hses' with h | h
  · exact Or.inl (DU.heart.isZero_iso eA (res_zero R h))
  · exact Or.inr (DU.heart.isZero_iso eC (res_zero R h))

theorem res_series {M : DX.heart.Obj} {l : List DX.heart.Obj} (h : CompSeries DX.heart M l) :
    ∃ l' : List DU.heart.Obj, CompSeries DU.heart (R.jStar M) l' ∧
      (∀ T, List.Mem T l' → ∃ S, List.Mem S l ∧ ¬ R.SupportedOnComplement S ∧
        DU.heart.Iso (R.jStar S) T) ∧
      (∀ S, List.Mem S l → ¬ R.SupportedOnComplement S → ∃ T, List.Mem T l' ∧
        DU.heart.Iso (R.jStar S) T) := by
  induction h with
  | nil hz => exact ⟨[], CompSeries.nil (res_zero R hz), (fun T h => by cases h),
      (fun S h => by cases h)⟩
  | @cons A M S l hS hses _ ih =>
    obtain ⟨l', hl', h1, h2⟩ := ih
    by_cases hsupp : R.SupportedOnComplement S
    · have hz : DU.heart.IsZero (R.jStar S) := (R.zero_iff_supp S).mpr hsupp
      have e := DU.heart.ses_zero_right (R.exact hses) hz
      refine ⟨l', series_iso _ hl' e, ?_, ?_⟩
      · intro T hT
        obtain ⟨S', hm, hn, e'⟩ := h1 T hT
        exact ⟨S', List.Mem.tail _ hm, hn, e'⟩
      · intro S' hm hn
        cases hm with
        | head => exact absurd hsupp hn
        | tail _ hm => exact h2 S' hm hn
    · refine ⟨R.jStar S :: l', CompSeries.cons (res_simple R hS hsupp) (R.exact hses) hl', ?_, ?_⟩
      · intro T hT
        cases hT with
        | head => exact ⟨S, List.Mem.head _, hsupp, DU.heart.iso_refl _⟩
        | tail _ hT =>
          obtain ⟨S', hm, hn, e'⟩ := h1 T hT
          exact ⟨S', List.Mem.tail _ hm, hn, e'⟩
      · intro S' hm hn
        cases hm with
        | head => exact ⟨R.jStar S, List.Mem.head _, DU.heart.iso_refl _⟩
        | tail _ hm =>
          obtain ⟨T, hT, e⟩ := h2 S' hm hn
          exact ⟨T, List.Mem.tail _ hT, e⟩

end Res

section Fou
variable {DE DF : PerverseDerived} (FT : FourierTransform DE DF)

theorem F_simple {S : DE.heart.Obj} (hS : IsSimple DE.heart S) : IsSimple DF.heart (FT.F S) := by
  refine ⟨fun hz => hS.1 (DE.heart.isZero_iso (FT.Finv_F S) (FT.Finv_zero _ hz)),
    fun A C hses => ?_⟩
  have h2 := DE.heart.ses_iso (DE.heart.iso_refl _) (FT.Finv_F S) (DE.heart.iso_refl _)
    (FT.Finv_exact hses)
  rcases hS.2 _ _ h2 with h | h
  · exact Or.inl (DF.heart.isZero_iso (FT.F_Finv A) (FT.F_zero _ h))
  · exact Or.inr (DF.heart.isZero_iso (FT.F_Finv C) (FT.F_zero _ h))

theorem Finv_simple {S : DF.heart.Obj} (hS : IsSimple DF.heart S) :
    IsSimple DE.heart (FT.Finv S) := by
  refine ⟨fun hz => hS.1 (DF.heart.isZero_iso (FT.F_Finv S) (FT.F_zero _ hz)),
    fun A C hses => ?_⟩
  have h2 := DF.heart.ses_iso (DF.heart.iso_refl _) (FT.F_Finv S) (DF.heart.iso_refl _)
    (FT.F_exact hses)
  rcases hS.2 _ _ h2 with h | h
  · exact Or.inl (DE.heart.isZero_iso (FT.Finv_F A) (FT.Finv_zero _ h))
  · exact Or.inr (DE.heart.isZero_iso (FT.Finv_F C) (FT.Finv_zero _ h))

theorem F_series {M : DE.heart.Obj} {l : List DE.heart.Obj} (h : CompSeries DE.heart M l) :
    CompSeries DF.heart (FT.F M) (l.map FT.F) := by
  induction h with
  | nil hz => exact CompSeries.nil (FT.F_zero _ hz)
  | cons hS hses _ ih => exact CompSeries.cons (F_simple FT hS) (FT.F_exact hses) ih

theorem Finv_series {M : DF.heart.Obj} {l : List DF.heart.Obj} (h : CompSeries DF.heart M l) :
    CompSeries DE.heart (FT.Finv M) (l.map FT.Finv) := by
  induction h with
  | nil hz => exact CompSeries.nil (FT.Finv_zero _ hz)
  | cons hS hses _ ih => exact CompSeries.cons (Finv_simple FT hS) (FT.Finv_exact hses) ih

end Fou

end OMA.P_mo_335719

open OMA.S_mo_335719 OMA.P_mo_335719 in
/-- Exact restriction maps composition series to composition series, dropping factors supported
on the complement and keeping the others simple; Jordan-Hölder gives surjectivity and
intermediate-extension uniqueness gives injectivity. The Fourier transform and its inverse are
exact equivalences, so they map composition series to composition series bijectively. -/
theorem OMA.solution : type_of% @OMA.S_mo_335719.main := by
  refine ⟨?_, ?_⟩
  · intro DX DU R K
    refine ⟨fun S _ => R.zero_iff_supp S, ?_, ?_, ?_⟩
    · rintro S ⟨k, l, hl, S', hm, e⟩ hns
      have hns' : ¬ R.SupportedOnComplement S' := by
        intro hs
        apply hns
        exact (R.zero_iff_supp S).mp
          (DU.heart.isZero_iso (R.map_iso e) ((R.zero_iff_supp S').mpr hs))
      obtain ⟨l', hl', _, h2⟩ := res_series R hl
      obtain ⟨T, hT, eT⟩ := h2 S' hm hns'
      exact ⟨k, l', series_iso _ hl' (R.t_exact k K), T, hT,
        DU.heart.iso_trans (DU.heart.iso_symm eT) (R.map_iso e)⟩
    · rintro T ⟨k, l2, hl2, T2, hm2, e2⟩
      obtain ⟨l, hl⟩ := DX.finiteLength.1 (DX.pH k K)
      obtain ⟨l', hl', h1, _⟩ := res_series R hl
      have hl'' := series_iso _ hl' (R.t_exact k K)
      have hf : HasFactor DU.heart l' T :=
        (DU.finiteLength.2 _ _ _ hl'' hl2 T).mpr ⟨T2, hm2, e2⟩
      obtain ⟨T', hT', e'⟩ := hf
      obtain ⟨S, hS, hns, eS⟩ := h1 T' hT'
      exact ⟨S, ⟨k, l, hl, S, hS, DX.heart.iso_refl _⟩, hns, DU.heart.iso_trans eS e'⟩
    · intro S₁ S₂ h1 h2 hn1 hn2
      exact ⟨R.ic_unique S₁ S₂ (subquot_simple _ h1) (subquot_simple _ h2) hn1 hn2,
        R.map_iso⟩
  · intro DE DF FT K
    refine ⟨?_, ?_, ?_⟩
    · rintro S ⟨k, l, hl, S', hm, e⟩
      refine ⟨k, l.map FT.F, series_iso _ (F_series FT hl) (FT.t_exact k K), FT.F S',
        List.mem_map_of_mem hm, FT.F_iso e⟩
    · rintro T ⟨k, l2, hl2, T2, hm2, e2⟩
      have hs := Finv_series FT hl2
      have e : DE.heart.Iso (FT.Finv (DF.pH k (FT.F_D K))) (DE.pH k K) :=
        DE.heart.iso_trans (FT.Finv_iso (DF.heart.iso_symm (FT.t_exact k K))) (FT.Finv_F _)
      refine ⟨FT.Finv T2, ⟨k, l2.map FT.Finv, series_iso _ hs e, FT.Finv T2,
        List.mem_map_of_mem hm2, DE.heart.iso_refl _⟩,
        DF.heart.iso_trans (FT.F_Finv T2) e2⟩
    · intro S₁ S₂ _ _
      refine ⟨fun h => ?_, FT.F_iso⟩
      exact DE.heart.iso_trans (DE.heart.iso_symm (FT.Finv_F S₁))
        (DE.heart.iso_trans (FT.Finv_iso h) (FT.Finv_F S₂))
