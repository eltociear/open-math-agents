import OMAStatements.S_mo_150535
import Mathlib

namespace OMA.Sol150535
open OMA.S_mo_150535

theorem cancel (C : PreadditiveCat) {X Y : C.Obj} (a b : C.Hom X Y)
    (h : C.addMor a b = a) : b = C.zeroMor X Y := by
  have e1 : C.addMor (C.negMor a) a = C.zeroMor X Y := by rw [C.add_comm]; exact C.add_neg a
  calc b = C.addMor (C.zeroMor X Y) b := (C.zero_add b).symm
    _ = C.addMor (C.addMor (C.negMor a) a) b := by rw [e1]
    _ = C.addMor (C.negMor a) (C.addMor a b) := C.add_assoc _ _ _
    _ = C.addMor (C.negMor a) a := by rw [h]
    _ = _ := e1

theorem split_facts (C : PreadditiveCat) (A B D : C.Obj)
    (iota : C.Hom A B) (kappa : C.Hom B D) (p : C.Hom B A) (s : C.Hom D B)
    (hsp : IsCompletedSplitting C A B D iota kappa p s) :
    IsOrderTwo C A B D iota kappa ∧ C.comp p s = C.zeroMor D A ∧
      IsShortExact C A B D iota kappa := by
  obtain ⟨hp, hs, hsum⟩ := hsp
  have h1 : kappa = C.addMor (C.comp (C.comp kappa iota) p) kappa := by
    conv_lhs => rw [← C.comp_id kappa, ← hsum, C.comp_add, ← C.comp_assoc, ← C.comp_assoc,
      hs, C.id_comp]
  have h1' : C.comp (C.comp kappa iota) p = C.zeroMor B D :=
    cancel C kappa _ (by rw [C.add_comm]; exact h1.symm)
  have hki : C.comp kappa iota = C.zeroMor A D := by
    rw [← C.comp_id (C.comp kappa iota), ← hp, ← C.comp_assoc, h1', C.zero_comp]
  have h2 : p = C.addMor p (C.comp (C.comp p s) kappa) := by
    conv_lhs => rw [← C.comp_id p, ← hsum, C.comp_add, ← C.comp_assoc, ← C.comp_assoc,
      hp, C.id_comp]
  have h2' : C.comp (C.comp p s) kappa = C.zeroMor B A := cancel C p _ h2.symm
  have hps : C.comp p s = C.zeroMor D A := by
    rw [← C.comp_id (C.comp p s), ← hs, ← C.comp_assoc, h2', C.zero_comp]
  refine ⟨hki, hps, ?_, ?_, ⟨hki, ?_⟩, ⟨hki, ?_⟩⟩
  · intro W g1 g2 h
    rw [← C.id_comp g1, ← C.id_comp g2, ← hp, C.comp_assoc, C.comp_assoc, h]
  · intro Z h1 h2 h
    rw [← C.comp_id h1, ← C.comp_id h2, ← hs, ← C.comp_assoc, ← C.comp_assoc, h]
  · intro W h hh
    refine ⟨C.comp p h, ?_, ?_⟩
    · have : h = C.addMor (C.comp iota (C.comp p h)) (C.zeroMor W B) := by
        conv_lhs => rw [← C.id_comp h, ← hsum, C.add_comp, C.comp_assoc, C.comp_assoc, hh,
          C.comp_zero]
      exact (this.trans (C.add_zero _)).symm
    · intro v hv
      rw [← hv, ← C.comp_assoc, hp, C.id_comp]
  · intro Z h hh
    refine ⟨C.comp h s, ?_, ?_⟩
    · have : h = C.addMor (C.zeroMor B Z) (C.comp (C.comp h s) kappa) := by
        conv_lhs => rw [← C.comp_id h, ← hsum, C.comp_add, ← C.comp_assoc, ← C.comp_assoc, hh,
          C.zero_comp]
      exact (this.trans (C.zero_add _)).symm
    · intro v hv
      rw [← hv, C.comp_assoc, hs, C.comp_id]

/-- The preadditive category with objects `n : ℕ` standing for `ZMod n` and additive maps. -/
abbrev ZC : PreadditiveCat where
  Obj := ℕ
  Hom m n := ZMod m →+ ZMod n
  id _ := AddMonoidHom.id _
  comp g f := g.comp f
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  comp_assoc h g f := by ext; simp
  zeroMor _ _ := 0
  addMor f g := f + g
  negMor f := -f
  add_assoc f g h := add_assoc f g h
  zero_add f := zero_add f
  add_zero f := add_zero f
  add_neg f := add_neg_cancel f
  add_comm f g := add_comm f g
  comp_add g f1 f2 := by ext; simp
  add_comp g1 g2 f := by ext; simp
  comp_zero g := by ext; simp
  zero_comp f := by ext; simp

theorem factor_inj {A B W : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]
    (ι : A →+ B) (hι : Function.Injective ι) (h : W →+ B) (hh : ∀ x, ∃ a, ι a = h x) :
    ∃ u : W →+ A, ι.comp u = h := by
  choose f hf using hh
  refine ⟨AddMonoidHom.mk' f (fun a b => hι (by rw [map_add, hf, hf, hf, map_add])), ?_⟩
  ext x; simp [hf]

theorem factor_surj {B D Z : Type} [AddCommGroup B] [AddCommGroup D] [AddCommGroup Z]
    (κ : B →+ D) (hκ : Function.Surjective κ) (h : B →+ Z) (hh : ∀ b, κ b = 0 → h b = 0) :
    ∃ u : D →+ Z, u.comp κ = h := by
  choose s hs using hκ
  have key : ∀ b b', κ b = κ b' → h b = h b' := by
    intro b b' e
    have := hh (b - b') (by rw [map_sub, e, sub_self])
    rw [map_sub, sub_eq_zero] at this; exact this
  refine ⟨AddMonoidHom.mk' (fun d => h (s d)) (fun a b => ?_), ?_⟩
  · rw [← map_add]; exact key _ _ (by rw [map_add, hs, hs, hs])
  · ext b; exact key _ _ (hs _)

def i2 : ZMod 2 →+ ZMod 4 := AddMonoidHom.mk' (fun x => 2 * (x.val : ZMod 4)) (by decide)
def k4 : ZMod 4 →+ ZMod 2 := AddMonoidHom.mk' (fun x => (x.val : ZMod 2)) (by decide)

theorem i2_inj : Function.Injective i2 := by
  intro a b h; revert a b h; decide
theorem k4_surj : Function.Surjective k4 := by
  intro b; revert b; decide
theorem ki : ∀ a, k4 (i2 a) = 0 := by decide
theorem exact4 : ∀ y, k4 y = 0 → ∃ a, i2 a = y := by decide

theorem part2 : ∃ (C : PreadditiveCat),
      (∃ (A1 B1 D1 : C.Obj) (iota1 : C.Hom A1 B1) (kappa1 : C.Hom B1 D1),
        ¬ IsOrderTwo C A1 B1 D1 iota1 kappa1) ∧
      (∃ (A2 B2 D2 : C.Obj) (iota2 : C.Hom A2 B2) (kappa2 : C.Hom B2 D2),
        IsOrderTwo C A2 B2 D2 iota2 kappa2 ∧
        ¬ IsExactAt C A2 B2 D2 iota2 kappa2) ∧
      (∃ (A3 B3 D3 : C.Obj) (iota3 : C.Hom A3 B3) (kappa3 : C.Hom B3 D3),
        IsShortExact C A3 B3 D3 iota3 kappa3 ∧
        ¬ ∃ (p3 : C.Hom B3 A3) (s3 : C.Hom D3 B3),
          IsCompletedSplitting C A3 B3 D3 iota3 kappa3 p3 s3) ∧
      (∃ (A4 B4 D4 : C.Obj) (iota4 : C.Hom A4 B4) (kappa4 : C.Hom B4 D4)
          (p4 : C.Hom B4 A4) (s4 : C.Hom D4 B4),
        IsCompletedSplitting C A4 B4 D4 iota4 kappa4 p4 s4) := by
  refine ⟨ZC, ⟨(2 : ℕ), (2 : ℕ), (2 : ℕ), AddMonoidHom.id _, AddMonoidHom.id _, ?_⟩,
    ⟨(2 : ℕ), (2 : ℕ), (2 : ℕ), (0 : ZMod 2 →+ ZMod 2), (0 : ZMod 2 →+ ZMod 2), ?_, ?_⟩,
    ⟨(2 : ℕ), (4 : ℕ), (2 : ℕ), i2, k4, ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩,
    ⟨(2 : ℕ), (2 : ℕ), (1 : ℕ), AddMonoidHom.id _, (0 : ZMod 2 →+ ZMod 1),
      AddMonoidHom.id _, (0 : ZMod 1 →+ ZMod 2), ?_, ?_, ?_⟩⟩
  · intro h
    have := DFunLike.congr_fun h (1 : ZMod 2)
    exact absurd this (by decide)
  · show (0 : ZMod 2 →+ ZMod 2).comp 0 = 0
    ext; simp
  · rintro ⟨_, K, k, e, ⟨_, hk⟩, he, hke⟩
    obtain ⟨u, hu, -⟩ := hk (W := (2 : ℕ)) (AddMonoidHom.id _) (by
      show (0 : ZMod 2 →+ ZMod 2).comp (AddMonoidHom.id _) = 0
      ext; simp)
    have hk0 : k = 0 := he (Z := (2 : ℕ)) k 0 (by
      change k.comp e = (0 : ZMod K →+ ZMod 2).comp e
      rw [show k.comp e = 0 from hke]; ext; simp)
    have := DFunLike.congr_fun hu (1 : ZMod 2)
    change k (u 1) = 1 at this
    rw [hk0, AddMonoidHom.zero_apply] at this
    exact absurd this (by decide)
  · intro W g1 g2 h
    ext x
    exact i2_inj (DFunLike.congr_fun h x)
  · intro Z h1 h2 h
    ext y
    obtain ⟨x, rfl⟩ := k4_surj y
    exact DFunLike.congr_fun h x
  · show k4.comp i2 = 0
    ext a; exact ki a
  · intro W h hh
    obtain ⟨u, hu⟩ := factor_inj i2 i2_inj h (fun x => exact4 _ (DFunLike.congr_fun hh x))
    refine ⟨u, hu, fun v hv => ?_⟩
    ext x
    exact i2_inj ((DFunLike.congr_fun hv x).trans (DFunLike.congr_fun hu x).symm)
  · show k4.comp i2 = 0
    ext a; exact ki a
  · intro Z h hh
    obtain ⟨u, hu⟩ := factor_surj k4 k4_surj h (fun b hb => by
      obtain ⟨a, rfl⟩ := exact4 b hb
      exact DFunLike.congr_fun hh a)
    refine ⟨u, hu, fun v hv => ?_⟩
    ext d
    obtain ⟨x, rfl⟩ := k4_surj d
    exact (DFunLike.congr_fun hv x).trans (DFunLike.congr_fun hu x).symm
  · rintro ⟨p, s, hp, -, -⟩
    have h1 := DFunLike.congr_fun hp (1 : ZMod 2)
    change p (i2 1) = 1 at h1
    have h2 : i2 1 = 2 := by decide
    rw [h2, show (2 : ZMod 4) = 1 + 1 from rfl, map_add] at h1
    revert h1
    generalize p 1 = t
    revert t; decide
  · ext; simp [ZC]
  · ext x; exact Subsingleton.elim _ _
  · ext; simp [ZC]

end OMA.Sol150535

open OMA.Sol150535 in
/-- Splitting identities give κι = 0, ps = 0 and the kernel/cokernel factorizations p∘h, h∘s;
the witnesses live in the category of groups ZMod n, with 0 → Z/2 → Z/4 → Z/2 → 0 non-split. -/
theorem OMA.solution : type_of% @OMA.S_mo_150535.main := by
  refine ⟨fun C A B D iota kappa => ⟨fun p s h => split_facts C A B D iota kappa p s h, ?_, ?_⟩,
    part2⟩
  · intro h
    refine ⟨⟨h.2.2.1.1, A, iota, C.id A, h.2.2.1, ?_, C.comp_id _⟩, h.2.2.1.1⟩
    intro Z h1 h2 e
    rwa [C.comp_id, C.comp_id] at e
  · exact fun h => h.1
