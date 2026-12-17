import OMAStatements.S_mo_362269
import Mathlib

namespace OMA.P_mo_362269
open OMA.S_mo_362269

theorem hom_ext {G : GroupData} {M N : GaloisRep G} (f g : GaloisHom M N)
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g; simp only [GaloisHom.mk.injEq]; funext v; exact h v

theorem sec_eq (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    (X : S.Obj) : E.map i (S.i0 X) = E.map i (S.i1 X) := by
  obtain ⟨e, he⟩ := E.proj_iso i X
  have h0 := E.map_comp i (S.proj X) (S.i0 X)
  have h1 := E.map_comp i (S.proj X) (S.i1 X)
  rw [S.proj_i0, E.map_id] at h0
  rw [S.proj_i1, E.map_id] at h1
  apply hom_ext
  intro w
  have hw := e.right_inv w
  rw [he] at hw
  rw [← hw]
  have a := congrArg (fun φ => GaloisHom.toFun φ (e.invHom.toFun w)) h0
  have b := congrArg (fun φ => GaloisHom.toFun φ (e.invHom.toFun w)) h1
  simp only [GaloisHom.id, GaloisHom.comp] at a b
  rw [← a, ← b]

theorem elem (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (h : A1Homotopic S f g) : E.map i f = E.map i g := by
  obtain ⟨H, h0, h1⟩ := h
  rw [← h0, ← h1, E.map_comp, E.map_comp, sec_eq]

theorem chain (S : A1Site) (G : GroupData) (E : EtaleCohomologyTheory S G) (i : Nat)
    {X Y : S.Obj} (f g : S.Hom X Y) (h : A1HomotopyRel S f g) : E.map i f = E.map i g := by
  induction h with
  | refl => rfl
  | step h => exact elem S G E i _ _ h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end OMA.P_mo_362269

open OMA.P_mo_362269 in
/-- Both sections are left inverses of the bijective pullback along the projection, hence
agree; functoriality propagates this to (chain) homotopies and homotopy equivalences. -/
theorem OMA.solution : type_of% @OMA.S_mo_362269.main := by
  refine ⟨sec_eq, elem, chain, ?_⟩
  intro S G E i X Y eqv
  have hl := chain S G E i _ _ eqv.left_hom
  have hr := chain S G E i _ _ eqv.right_hom
  rw [E.map_comp, E.map_id] at hl hr
  refine ⟨⟨E.map i eqv.toMor, E.map i eqv.invMor, ?_, ?_⟩, rfl, rfl⟩
  · intro v
    have := congrArg (fun φ => OMA.S_mo_362269.GaloisHom.toFun φ v) hr
    simpa [OMA.S_mo_362269.GaloisHom.comp, OMA.S_mo_362269.GaloisHom.id] using this
  · intro v
    have := congrArg (fun φ => OMA.S_mo_362269.GaloisHom.toFun φ v) hl
    simpa [OMA.S_mo_362269.GaloisHom.comp, OMA.S_mo_362269.GaloisHom.id] using this
