import OMAStatements.S_mo_303293
import Mathlib

namespace OMA.P_mo_303293
open OMA.S_mo_303293

theorem iso_right (C : CatData) {A B X Y : C.Obj} (e : C.Hom A B) (f : C.Hom X Y)
    (hf : IsIso C f) : Ortho C e f := by
  obtain ⟨k, hk1, hk2⟩ := hf
  intro u v h
  refine ⟨C.comp k v, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc k v e, ← h, ← C.comp_assoc k f u, hk1, C.id_comp]
  · rw [← C.comp_assoc f k v, hk2, C.id_comp]
  · intro h' _ hv
    rw [← hv, ← C.comp_assoc k f h', hk1, C.id_comp]

theorem iso_left (C : CatData) {A B X Y : C.Obj} (e : C.Hom A B) (m : C.Hom X Y)
    (he : IsIso C e) : Ortho C e m := by
  obtain ⟨k, hk1, hk2⟩ := he
  intro u v h
  refine ⟨C.comp u k, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc u k e, hk1, C.comp_id]
  · rw [← C.comp_assoc m u k, h, C.comp_assoc v e k, hk2, C.comp_id]
  · intro h' hu _
    rw [← hu, C.comp_assoc h' e k, hk2, C.comp_id]

theorem ortho_comp (C : CatData) {A B X Y Z : C.Obj} (e : C.Hom A B) (f : C.Hom X Y)
    (g : C.Hom Y Z) (hf : Ortho C e f) (hg : Ortho C e g) : Ortho C e (C.comp g f) := by
  intro u v h
  obtain ⟨h1, ⟨h1e, h1g⟩, h1u⟩ := hg (C.comp f u) v (by rw [← C.comp_assoc g f u]; exact h)
  obtain ⟨h2, ⟨h2e, h2f⟩, h2u⟩ := hf u h1 h1e.symm
  refine ⟨h2, ⟨h2e, ?_⟩, ?_⟩
  · rw [C.comp_assoc g f h2, h2f, h1g]
  · intro h' hu hv
    exact h2u h' hu (h1u _ (by rw [C.comp_assoc f h' e, hu])
      (by rw [← C.comp_assoc g f h']; exact hv))

theorem pb_uniq (C : CatData) {P A B Y : C.Obj} (p₁ : C.Hom P A) (p₂ : C.Hom P B)
    (f : C.Hom A Y) (g : C.Hom B Y) (hp : IsPullback C p₁ p₂ f g) {T : C.Obj}
    (a b : C.Hom T P) (h1 : C.comp p₁ a = C.comp p₁ b) (h2 : C.comp p₂ a = C.comp p₂ b) :
    a = b := by
  obtain ⟨sq, univ⟩ := hp
  obtain ⟨w0, -, w0u⟩ := univ (C.comp p₁ b) (C.comp p₂ b)
    (by rw [← C.comp_assoc f p₁ b, sq, C.comp_assoc g p₂ b])
  exact (w0u a h1 h2).trans (w0u b rfl rfl).symm

theorem ortho_pullback (C : CatData) {A' B' P A B Y : C.Obj} (e : C.Hom A' B')
    (p₁ : C.Hom P A) (p₂ : C.Hom P B) (f : C.Hom A Y) (g : C.Hom B Y)
    (hp : IsPullback C p₁ p₂ f g) (hg : Ortho C e g) : Ortho C e p₁ := by
  have sq := hp.1
  intro u v h
  have h0 : C.comp g (C.comp p₂ u) = C.comp (C.comp f v) e := by
    rw [← C.comp_assoc g p₂ u, ← sq, C.comp_assoc f p₁ u, h, C.comp_assoc f v e]
  obtain ⟨k, ⟨ke, kg⟩, ku⟩ := hg (C.comp p₂ u) (C.comp f v) h0
  obtain ⟨w, ⟨w1, w2⟩, wu⟩ := hp.2 v k kg.symm
  refine ⟨w, ⟨?_, w1⟩, ?_⟩
  · apply pb_uniq C p₁ p₂ f g hp
    · rw [← C.comp_assoc p₁ w e, w1, h]
    · rw [← C.comp_assoc p₂ w e, w2, ke]
  · intro h' hu hv
    exact wu h' hv (ku (C.comp p₂ h') (by rw [C.comp_assoc p₂ h' e, hu])
      (by rw [← C.comp_assoc g p₂ h', ← sq, C.comp_assoc f p₁ h', hv]))

theorem ortho_retract (C : CatData) {A' B' A B X Y : C.Obj} (e : C.Hom A' B')
    (f : C.Hom A B) (g : C.Hom X Y) (hr : IsRetract C f g) (hg : Ortho C e g) :
    Ortho C e f := by
  obtain ⟨i₁, r₁, i₂, r₂, hr1, hr2, hi, hrr⟩ := hr
  intro u v h
  have h0 : C.comp g (C.comp i₁ u) = C.comp (C.comp i₂ v) e := by
    rw [← C.comp_assoc g i₁ u, hi, C.comp_assoc i₂ f u, h, C.comp_assoc i₂ v e]
  obtain ⟨k, ⟨ke, kg⟩, ku⟩ := hg _ _ h0
  refine ⟨C.comp r₁ k, ⟨?_, ?_⟩, ?_⟩
  · rw [C.comp_assoc r₁ k e, ke, ← C.comp_assoc r₁ i₁ u, hr1, C.id_comp]
  · rw [← C.comp_assoc f r₁ k, hrr, C.comp_assoc r₂ g k, kg, ← C.comp_assoc r₂ i₂ v, hr2,
      C.id_comp]
  · intro h' hu hv
    have hk : C.comp i₁ h' = k := ku _ (by rw [C.comp_assoc i₁ h' e, hu])
      (by rw [← C.comp_assoc g i₁ h', hi, C.comp_assoc i₂ f h', hv])
    rw [← hk, ← C.comp_assoc r₁ i₁ h', hr1, C.id_comp]

theorem ortho_cancel (C : CatData) {A B X Y Z : C.Obj} (e : C.Hom A B) (f : C.Hom X Y)
    (g : C.Hom Y Z) (hgf : Ortho C e (C.comp g f)) (hg : IsMono C g) : Ortho C e f := by
  intro u v h
  obtain ⟨k, ⟨ke, kg⟩, ku⟩ := hgf u (C.comp g v)
    (by rw [C.comp_assoc g f u, h, C.comp_assoc g v e])
  refine ⟨k, ⟨ke, hg _ _ (by rw [← C.comp_assoc g f k]; exact kg)⟩, ?_⟩
  intro h' hu hv
  exact ku h' hu (by rw [C.comp_assoc g f h', hv])

theorem splitEpi_eff (C : CatData) {A B K : C.Obj} (e : C.Hom A B) (p₁ p₂ : C.Hom K A)
    (hs : IsSplitEpi C e) (hp : IsPullback C p₁ p₂ e e) : IsEffectiveEpi C e := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨K, p₁, p₂, hp, hp.1, ?_⟩
  intro T q hq
  obtain ⟨w, ⟨w1, w2⟩, -⟩ := hp.2 (C.comp s e) (C.id A)
    (by rw [← C.comp_assoc e s e, hs, C.id_comp, C.comp_id])
  refine ⟨C.comp q s, ?_, ?_⟩
  · calc C.comp (C.comp q s) e = C.comp q (C.comp s e) := C.comp_assoc _ _ _
      _ = C.comp q (C.comp p₁ w) := by rw [w1]
      _ = C.comp (C.comp q p₁) w := (C.comp_assoc _ _ _).symm
      _ = C.comp (C.comp q p₂) w := by rw [hq]
      _ = C.comp q (C.comp p₂ w) := C.comp_assoc _ _ _
      _ = q := by rw [w2, C.comp_id]
  · intro h' hh
    rw [← hh, C.comp_assoc h' e s, hs, C.comp_id]

theorem eff_epi (C : CatData) {A B : C.Obj} (e : C.Hom A B) (he : IsEffectiveEpi C e) :
    IsEpi C e := by
  obtain ⟨K, p₁, p₂, -, hc1, hc2⟩ := he
  intro Z a b h
  obtain ⟨k, -, ku⟩ := hc2 (C.comp a e)
    (by rw [C.comp_assoc a e p₁, hc1, C.comp_assoc a e p₂])
  exact (ku a rfl).trans (ku b h.symm).symm

theorem regMono_ortho (C : CatData) {A B X Y : C.Obj} (e : C.Hom A B) (m : C.Hom X Y)
    (hm : IsRegMono C m) (he : IsEpi C e) : Ortho C e m := by
  obtain ⟨Z, f, g, hfg, huniv⟩ := hm
  intro u v h
  have hv : C.comp f v = C.comp g v := he _ _
    (by rw [C.comp_assoc f v e, ← h, ← C.comp_assoc f m u, hfg, C.comp_assoc g m u, h,
      C.comp_assoc g v e])
  obtain ⟨k, km, ku⟩ := huniv v hv
  obtain ⟨k2, -, k2u⟩ := huniv (C.comp m u)
    (by rw [← C.comp_assoc f m u, hfg, C.comp_assoc g m u])
  refine ⟨k, ⟨?_, km⟩, fun h' _ hv' => ku h' hv'⟩
  exact (k2u (C.comp k e) (by rw [← C.comp_assoc m k e, km, h])).trans (k2u u rfl).symm

theorem mono_ortho_eff (C : CatData) {A B X Y : C.Obj} (e : C.Hom A B) (m : C.Hom X Y)
    (hm : IsMono C m) (he : IsEffectiveEpi C e) : Ortho C e m := by
  have hepi : IsEpi C e := eff_epi C e he
  obtain ⟨K, p₁, p₂, -, hc1, hc2⟩ := he
  intro u v h
  have hu : C.comp u p₁ = C.comp u p₂ := hm _ _
    (by rw [← C.comp_assoc m u p₁, h, C.comp_assoc v e p₁, hc1, ← C.comp_assoc v e p₂, ← h,
      C.comp_assoc m u p₂])
  obtain ⟨k, ke, ku⟩ := hc2 u hu
  exact ⟨k, ⟨ke, hepi _ _ (by rw [C.comp_assoc m k e, ke, h])⟩, fun h' hu' _ => ku h' hu'⟩

theorem mono_of_ortho_split (C : CatData) (hco : HasBinCoprod C) {X Y : C.Obj} (m : C.Hom X Y)
    (hm : ∀ {A B : C.Obj} (e : C.Hom A B), IsSplitEpi C e → Ortho C e m) : IsMono C m := by
  intro Z a b h
  obtain ⟨S, inl, inr, hS⟩ := hco Z Z
  obtain ⟨nab, ⟨n1, n2⟩, -⟩ := hS (C.id Z) (C.id Z)
  obtain ⟨ab, ⟨ab1, ab2⟩, -⟩ := hS a b
  obtain ⟨t, -, tu⟩ := hS (C.comp m a) (C.comp m a)
  have e1 : C.comp m ab = t := tu _ (by rw [C.comp_assoc m ab inl, ab1])
    (by rw [C.comp_assoc m ab inr, ab2, h])
  have e2 : C.comp (C.comp m a) nab = t := tu _
    (by rw [C.comp_assoc (C.comp m a) nab inl, n1, C.comp_id])
    (by rw [C.comp_assoc (C.comp m a) nab inr, n2, C.comp_id])
  obtain ⟨k, ⟨ke, -⟩, -⟩ := hm nab ⟨inl, n1⟩ ab (C.comp m a) (e1.trans e2.symm)
  have ha : a = k := by
    calc a = C.comp ab inl := ab1.symm
      _ = C.comp (C.comp k nab) inl := by rw [ke]
      _ = C.comp k (C.comp nab inl) := C.comp_assoc _ _ _
      _ = k := by rw [n1, C.comp_id]
  have hb : b = k := by
    calc b = C.comp ab inr := ab2.symm
      _ = C.comp (C.comp k nab) inr := by rw [ke]
      _ = C.comp k (C.comp nab inr) := C.comp_assoc _ _ _
      _ = k := by rw [n2, C.comp_id]
  exact ha.trans hb.symm

theorem iso_of_mono_eff (C : CatData) {A B : C.Obj} (e : C.Hom A B) (hm : IsMono C e)
    (he : IsEffectiveEpi C e) : IsIso C e := by
  have hepi : IsEpi C e := eff_epi C e he
  obtain ⟨K, p₁, p₂, -, hc1, hc2⟩ := he
  have hpp : p₁ = p₂ := hm _ _ hc1
  obtain ⟨k, ke, -⟩ := hc2 (C.id A) (by rw [hpp])
  exact ⟨k, ke, hepi _ _ (by rw [C.comp_assoc e k e, ke, C.comp_id, C.id_comp])⟩

theorem hom_ext {A B : FinPoset} (f g : PosetHom A B) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  have h' := h
  simp only at h'
  subst h'
  rfl

theorem d_mono : IsMono finPosetCat discToChain := by
  intro Z a b h
  apply hom_ext
  exact congrArg (fun k : PosetHom Z boolChain => k.toFun) h

theorem d_epi : IsEpi finPosetCat discToChain := by
  intro Z a b h
  apply hom_ext
  exact congrArg (fun k : PosetHom boolDisc Z => k.toFun) h

theorem d_not_iso : ¬ IsIso finPosetCat discToChain := by
  rintro ⟨g, h1, -⟩
  have hmono : g.toFun (0 : Fin 2) = g.toFun (1 : Fin 2) :=
    g.monotone (x := (0 : Fin 2)) (y := (1 : Fin 2)) (by decide : ((0 : Fin 2)).val ≤ ((1 : Fin 2)).val)
  have hid : ∀ x : Fin 2, g.toFun x = x := fun x =>
    congrFun (congrArg (fun k : PosetHom boolDisc boolDisc => k.toFun) h1) x
  have hmono' : (g.toFun (0 : Fin 2) : Fin 2) = (g.toFun (1 : Fin 2) : Fin 2) := hmono
  have h0 : (g.toFun (0 : Fin 2) : Fin 2) = (0 : Fin 2) := hid (0 : Fin 2)
  have h1' : (g.toFun (1 : Fin 2) : Fin 2) = (1 : Fin 2) := hid (1 : Fin 2)
  have h01 : (0 : Fin 2) = 1 := h0.symm.trans (hmono'.trans h1')
  exact absurd h01 (by decide)

end OMA.P_mo_303293

open OMA.S_mo_303293 OMA.P_mo_303293

/-- Each closure property of `L^⊥` is a direct diagram chase with the unique lifts; split epis with
kernel pairs are coequalizers of them, monos lift against effective epis, the codiagonal of a
coproduct forces `SplitEpi^⊥ ⊆ Mono`, and in finite posets the identity-on-points map from the
discrete to the chain order is a mono-epi that is not an isomorphism. -/
theorem OMA.solution : type_of% @OMA.S_mo_303293.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C L
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro X Y f hf A B e _
      exact iso_right C e f hf
    · intro X Y Z f g hf hg A B e he
      exact ortho_comp C e f g (hf e he) (hg e he)
    · intro P A B Y p₁ p₂ f g hp hg A' B' e he
      exact ortho_pullback C e p₁ p₂ f g hp (hg e he)
    · intro A B X Y f g hr hg A' B' e he
      exact ortho_retract C e f g hr (hg e he)
    · intro X Y Z f g hgf hg A B e he
      exact ortho_cancel C e f g (hgf e he) hg
  · intro C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B K e p₁ p₂ hs hp
      exact splitEpi_eff C e p₁ p₂ hs hp
    · intro A B e he
      exact eff_epi C e he
    · intro X Y m hm A B e he
      exact regMono_ortho C e m hm he
    · intro X Y m hm A B e he
      exact mono_ortho_eff C e m hm he
    · intro hco X Y m h
      exact mono_of_ortho_split C hco m (fun e he => h e he)
    · intro hk hco X Y m
      constructor
      · intro h
        refine mono_of_ortho_split C hco m (fun e he => ?_)
        obtain ⟨K, p₁, p₂, hp⟩ := hk e
        exact h e (splitEpi_eff C e p₁ p₂ he hp)
      · intro hm A B e he
        exact mono_ortho_eff C e m hm he
  · intro C L R hofs
    obtain ⟨hR, hL, hfac⟩ := hofs
    have isoLR : ∀ {X Y : C.Obj} (f : C.Hom X Y), (L f ∧ R f) ↔ IsIso C f := by
      intro X Y f
      constructor
      · rintro ⟨hl, hr⟩
        obtain ⟨k, ⟨k1, k2⟩, -⟩ := (hR f).1 hr f hl (C.id X) (C.id Y)
          (by rw [C.comp_id, C.id_comp])
        exact ⟨k, k1, k2⟩
      · intro hiso
        exact ⟨(hL f).2 (fun m _ => iso_left C f m hiso),
          (hR f).2 (fun e _ => iso_right C e f hiso)⟩
    refine ⟨isoLR, ?_⟩
    intro hco hsp
    have Rmono : ∀ {X Y : C.Obj} (m : C.Hom X Y), R m → IsMono C m := by
      intro X Y m hr
      exact mono_of_ortho_split C hco m (fun e he => (hR m).1 hr e (hsp e he))
    refine ⟨Rmono, ?_⟩
    constructor
    · intro hRM A B l hl hml
      exact (isoLR l).1 ⟨hl, (hRM l).2 hml⟩
    · intro hLM X Y m
      constructor
      · exact Rmono m
      · intro hm
        obtain ⟨M, l, r, hl, hr, hlr⟩ := hfac m
        subst hlr
        have hlmono : IsMono C l := by
          intro Z a b h
          apply hm
          rw [C.comp_assoc r l a, h, ← C.comp_assoc r l b]
        have hiso := hLM l hl hlmono
        exact (hR _).2 (fun e he => ortho_comp C e l r (iso_right C e l hiso) ((hR r).1 hr e he))
  · refine ⟨d_mono, d_epi, d_not_iso, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨k, ⟨k1, k2⟩, -⟩ := h discToChain d_epi (finPosetCat.id boolDisc)
        (finPosetCat.id boolChain) (hom_ext _ _ rfl)
      exact d_not_iso ⟨k, k1, k2⟩
    · intro A B e he
      exact mono_ortho_eff finPosetCat e discToChain d_mono he
    · intro h
      exact d_not_iso (iso_of_mono_eff finPosetCat discToChain d_mono h)
