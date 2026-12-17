import OMAStatements.S_mo_498652
import Mathlib

namespace OMA.P_mo_498652

open OMA.S_mo_498652

def isoTrans {C : QLinCat} {X Y Z : C.Obj} (f : QIso C X Y) (g : QIso C Y Z) : QIso C X Z where
  toFun := C.comp g.toFun f.toFun
  invFun := C.comp f.invFun g.invFun
  left_inv := by
    rw [C.comp_assoc, ← C.comp_assoc g.invFun g.toFun f.toFun, g.left_inv, C.id_comp, f.left_inv]
  right_inv := by
    rw [C.comp_assoc, ← C.comp_assoc f.toFun f.invFun g.invFun, f.right_inv, C.id_comp, g.right_inv]

def isoSymm {C : QLinCat} {X Y : C.Obj} (f : QIso C X Y) : QIso C Y X where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

def isoMap {C D : QLinCat} (F : QLinFunctor C D) {X Y : C.Obj} (f : QIso C X Y) :
    QIso D (F.obj X) (F.obj Y) where
  toFun := F.map f.toFun
  invFun := F.map f.invFun
  left_inv := by rw [← F.map_comp, f.left_inv, F.map_id]
  right_inv := by rw [← F.map_comp, f.right_inv, F.map_id]

theorem reflect {C D : QLinCat} (F : QLinFunctor C D) (hF : IsFullyFaithful F) {X Y : C.Obj}
    (i : QIso D (F.obj X) (F.obj Y)) : Nonempty (QIso C X Y) := by
  obtain ⟨f, hf⟩ := hF.1 i.toFun
  obtain ⟨g, hg⟩ := hF.1 i.invFun
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply hF.2; rw [F.map_comp, hf, hg, i.left_inv, F.map_id]
  · apply hF.2; rw [F.map_comp, hf, hg, i.right_inv, F.map_id]

theorem splitIso {C : QLinCat} {M N Y : C.Obj} (s : C.Hom M N) (r : C.Hom N M)
    (s' : C.Hom Y N) (r' : C.Hom N Y) (h1 : C.comp r s = C.id M) (h2 : C.comp r' s' = C.id Y)
    (h3 : C.comp s' r' = C.comp s r) : Nonempty (QIso C M Y) := by
  refine ⟨⟨C.comp r' s, C.comp r s', ?_, ?_⟩⟩
  · rw [C.comp_assoc, ← C.comp_assoc s' r' s, h3, C.comp_assoc, h1, C.comp_id, h1]
  · rw [C.comp_assoc, ← C.comp_assoc s r s', ← h3, C.comp_assoc, h2, C.comp_id, h2]

theorem part1 (Ck CL : QLinCat) (d : Nat) (T : TracePair Ck CL d) (hd : 1 ≤ d) (M : Ck.Obj) :
    Ck.comp (Ck.smul ((d : ℚ)⁻¹) (T.trace M)) (T.unit M) = Ck.id M := by
  rw [Ck.comp_smul_left, T.trace_comp_unit, Ck.smul_mul, inv_mul_cancel₀, Ck.smul_one]
  exact_mod_cast (by omega : d ≠ 0)

theorem ratSum_const (d : Nat) (v : ℚ) : ratSum d (diagVec d v) = d * v := by
  unfold ratSum
  suffices h : ∀ k (hk : k ≤ d), ratSum.go d (diagVec d v) k hk = k * v from h d le_rfl
  intro k
  induction k with
  | zero => intro hk; simp [ratSum.go]
  | succ k ih =>
    intro hk
    rw [ratSum.go, ih]
    simp [diagVec]; ring

end OMA.P_mo_498652

/-- Trace/d splits the unit; fully faithful functors reflect isos and lift idempotents; descent via splitting the lifted idempotent; averaging computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_498652.main := by
  open OMA.S_mo_498652 OMA.P_mo_498652 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ck CL d T hd M
    have h := part1 Ck CL d T hd M
    refine ⟨⟨T.unit M, _, h⟩, Ck.comp (T.unit M) (Ck.smul ((d : ℚ)⁻¹) (T.trace M)),
      T.unit M, Ck.smul ((d : ℚ)⁻¹) (T.trace M), ?_, h, rfl⟩
    rw [Ck.comp_assoc, ← Ck.comp_assoc _ (T.unit M), h, Ck.id_comp]
  · intro C D F hF
    refine ⟨fun X Y ⟨i⟩ => reflect F hF i, ?_⟩
    intro X e he
    obtain ⟨eC, heC⟩ := hF.1 e
    refine ⟨eC, heC, ?_, fun eC' h' => hF.2 _ _ (h'.trans heC.symm)⟩
    apply hF.2; rw [F.map_comp, heC, he]
  · intro AVk AVL Motk MotL d h1k h1L T bcAV resAV hd hic hk hL hbc hres M A ⟨i⟩
    obtain ⟨j⟩ := hres A
    -- M → res (bc M) ≅ res (h1L A) ≅ h1k (resAV A)
    let k : QIso Motk (T.res.obj (T.bc.obj M)) (h1k.obj (resAV.obj A)) :=
      isoTrans (isoMap T.res i) (isoSymm j)
    have hp := part1 Motk MotL d T hd M
    let s := Motk.comp k.toFun (T.unit M)
    let r := Motk.comp (Motk.smul ((d : ℚ)⁻¹) (T.trace M)) k.invFun
    have hrs : Motk.comp r s = Motk.id M := by
      simp only [r, s]
      rw [Motk.comp_assoc, ← Motk.comp_assoc k.invFun k.toFun, k.left_inv, Motk.id_comp, hp]
    refine ⟨⟨s, r, hrs⟩, ?_⟩
    obtain ⟨eC, heC⟩ := hk.1 (Motk.comp s r)
    have hidem : AVk.comp eC eC = eC := by
      apply hk.2
      rw [h1k.map_comp, heC, Motk.comp_assoc, ← Motk.comp_assoc r s r, hrs, Motk.id_comp]
    obtain ⟨Y, s', r', h2, h3⟩ := hic eC hidem
    have h2' : Motk.comp (h1k.map r') (h1k.map s') = Motk.id (h1k.obj Y) := by
      rw [← h1k.map_comp, h2, h1k.map_id]
    have h3' : Motk.comp (h1k.map s') (h1k.map r') = Motk.comp s r := by
      rw [← h1k.map_comp, h3, heC]
    obtain ⟨u⟩ := splitIso s r (h1k.map s') (h1k.map r') hrs h2' h3'
    refine ⟨Y, ⟨isoSymm u⟩, ?_⟩
    obtain ⟨v⟩ := hbc Y
    exact reflect h1L hL (isoTrans v (isoTrans (isoMap T.bc (isoSymm u)) i))
  · intro d hd
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have key : ∀ v : ℚ, avgTrace d (diagVec d v) = v := by
      intro v; rw [avgTrace, ratSum_const]; field_simp
    exact ⟨key, fun f => by rw [key]⟩
