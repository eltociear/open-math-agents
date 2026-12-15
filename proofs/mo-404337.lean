import OMAStatements.S_mo_404337
import Mathlib.Logic.Small.Set

namespace OMA.P_mo_404337

universe u v

open OMA.S_mo_404337

theorem truth {F₁ : KripkeFrame.{u}} {F₂ : KripkeFrame.{v}} (f : BoundedMorphism F₁ F₂)
    (V : Nat → F₂.World → Prop) (φ : ModalFormula) :
    ∀ x, satisfies F₁ (fun n y => V n (f.toFun y)) x φ ↔ satisfies F₂ V (f.toFun x) φ := by
  induction φ with
  | var n => intro x; exact Iff.rfl
  | bot => intro x; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro x
    simp only [satisfies]
    rw [ihφ, ihψ]
  | box φ ih =>
    intro x
    simp only [satisfies]
    constructor
    · intro h v' hv'
      obtain ⟨y, hy, rfl⟩ := f.back x v' hv'
      exact (ih y).1 (h y hy)
    · intro h y hy
      exact (ih y).2 (h _ (f.forth x y hy))

theorem pres {F₁ : KripkeFrame.{u}} {F₂ : KripkeFrame.{v}} (f : BoundedMorphism F₁ F₂)
    (hf : Function.Surjective f.toFun) (φ : ModalFormula) (h : frameValid F₁ φ) :
    frameValid F₂ φ := by
  intro V w
  obtain ⟨x, rfl⟩ := hf w
  exact (truth f V φ x).1 (h _ x)

def incl (F : KripkeFrame.{u}) (w : F.World) : BoundedMorphism (genSubframe F w) F where
  toFun x := x.1
  forth _ _ h := h
  back x y' h := ⟨⟨y', Relation.ReflTransGen.tail x.2 h⟩, h, rfl⟩

def inj {I : Type v} (F : I → KripkeFrame.{u}) (i : I) : BoundedMorphism (F i) (disjointUnion F) where
  toFun x := ⟨i, x⟩
  forth _ _ h := ⟨rfl, h⟩
  back x y' h := by
    obtain ⟨j, y⟩ := y'
    obtain ⟨hij, hr⟩ := h
    cases hij
    exact ⟨y, hr, rfl⟩

theorem part1 (F : KripkeFrame.{u}) (φ : ModalFormula) :
    frameValid F φ ↔ ∀ w : F.World, frameValid (genSubframe F w) φ := by
  constructor
  · intro h w V x
    let V' : Nat → F.World → Prop := fun n y => ∃ hy : Relation.ReflTransGen F.rel w y, V n ⟨y, hy⟩
    have hV : (fun n (y : (genSubframe F w).World) => V' n ((incl F w).toFun y)) = V := by
      funext n y
      apply propext
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩
    rw [← hV]
    exact (truth (incl F w) V' φ x).2 (h V' _)
  · intro h V w
    exact (truth (incl F w) V φ ⟨w, Relation.ReflTransGen.refl⟩).1 (h w _ _)

theorem part2 {I : Type v} (F : I → KripkeFrame.{u}) (φ : ModalFormula) :
    frameValid (disjointUnion F) φ ↔ ∀ i : I, frameValid (F i) φ := by
  constructor
  · intro h i V x
    let V' : Nat → (disjointUnion F).World → Prop :=
      fun n y => ∃ hy : y.1 = i, V n (hy ▸ y.2)
    have hV : (fun n (y : (F i).World) => V' n ((inj F i).toFun y)) = V := by
      funext n y
      apply propext
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
    rw [← hV]
    exact (truth (inj F i) V' φ x).2 (h V' _)
  · intro h V w
    obtain ⟨i, x⟩ := w
    exact (truth (inj F i) V φ x).1 (h i _ _)

def reach {W : Type u} (R : W → W → Prop) (w : W) : Nat → Set W
  | 0 => {w}
  | n + 1 => ⋃ x : reach R w n, {y | R x.1 y}

theorem reach_small {W : Type u} (R : W → W → Prop) (w : W)
    (hS : ∀ x, Small.{0} {y : W // R x y}) : ∀ n, Small.{0} (reach R w n) := by
  intro n
  induction n with
  | zero => simp only [reach]; infer_instance
  | succ n ih =>
    simp only [reach]
    have : ∀ x : reach R w n, Small.{0} ({y | R x.1 y} : Set W) := fun x => hS x.1
    infer_instance

theorem rtg_small {W : Type u} (R : W → W → Prop) (w : W)
    (hS : ∀ x, Small.{0} {y : W // R x y}) :
    Small.{0} ({y | Relation.ReflTransGen R w y} : Set W) := by
  have : ∀ n, Small.{0} (reach R w n) := reach_small R w hS
  apply small_subset (s := ⋃ n, reach R w n)
  intro y hy
  change Relation.ReflTransGen R w y at hy
  induction hy with
  | refl => exact Set.mem_iUnion.2 ⟨0, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ih
    refine Set.mem_iUnion.2 ⟨n + 1, ?_⟩
    simp only [reach]
    exact Set.mem_iUnion.2 ⟨⟨_, hn⟩, hbc⟩

noncomputable def shrinkFrame (G : KripkeFrame.{u}) [Small.{0} G.World] : KripkeFrame.{0} where
  World := Shrink G.World
  rel a b := G.rel ((equivShrink G.World).symm a) ((equivShrink G.World).symm b)

noncomputable def toShrink (G : KripkeFrame.{u}) [Small.{0} G.World] :
    BoundedMorphism G (shrinkFrame G) where
  toFun x := equivShrink G.World x
  forth x y h := by simpa [shrinkFrame] using h
  back x y' h := ⟨(equivShrink G.World).symm y', by simpa [shrinkFrame] using h,
    (equivShrink G.World).apply_symm_apply y'⟩

noncomputable def fromShrink (G : KripkeFrame.{u}) [Small.{0} G.World] :
    BoundedMorphism (shrinkFrame G) G where
  toFun x := (equivShrink G.World).symm x
  forth x y h := h
  back x y' h := ⟨equivShrink G.World y', by simpa [shrinkFrame] using h, by simp⟩

theorem shrink_valid (G : KripkeFrame.{u}) [Small.{0} G.World] (φ : ModalFormula) :
    frameValid (shrinkFrame G) φ ↔ frameValid G φ :=
  ⟨pres (fromShrink G) (equivShrink G.World).symm.surjective φ,
   pres (toShrink G) (equivShrink G.World).surjective φ⟩

theorem part4 (F : KripkeFrame.{1})
    (hS : ∀ w : F.World, Small.{0} {x : F.World // F.rel w x}) :
    ∃ G : KripkeFrame.{0}, ∀ φ : ModalFormula, frameValid G φ ↔ frameValid F φ := by
  have hsm : ∀ w : F.World, Small.{0} (genSubframe F w).World := fun w =>
    rtg_small F.rel w hS
  let logic : F.World → Set ModalFormula := fun w => {φ | frameValid (genSubframe F w) φ}
  let I : Type := {S : Set ModalFormula // ∃ w, S = logic w}
  let pick : I → F.World := fun i => Classical.choose i.2
  have hpick : ∀ i : I, i.1 = logic (pick i) := fun i => Classical.choose_spec i.2
  let H : I → KripkeFrame.{0} := fun i => shrinkFrame (genSubframe F (pick i))
  refine ⟨disjointUnion H, fun φ => ?_⟩
  rw [part2, part1]
  constructor
  · intro h w
    have h1 := (shrink_valid _ φ).1 (h ⟨logic w, w, rfl⟩)
    have h2 : φ ∈ logic (pick ⟨logic w, w, rfl⟩) := h1
    rw [← hpick ⟨logic w, w, rfl⟩] at h2
    exact h2
  · intro h i
    exact (shrink_valid _ φ).2 (h (pick i))

end OMA.P_mo_404337

/-- Bounded morphisms preserve truth (proved by induction on formulas); generated-subframe and
disjoint-union inclusions are bounded morphisms; locally small frames have small generated
subframes, so a set-indexed disjoint union of shrunk generated subframes has the same logic. -/
theorem OMA.solution : type_of% @OMA.S_mo_404337.main :=
  ⟨fun F φ => OMA.P_mo_404337.part1 F φ,
   fun _ F φ => OMA.P_mo_404337.part2 F φ,
   fun _ _ f hf φ => OMA.P_mo_404337.pres f hf φ,
   fun F hS => OMA.P_mo_404337.part4 F hS⟩
