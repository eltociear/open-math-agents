import OMAStatements.S_mo_359947
import Mathlib

namespace OMA.P_mo_359947

open OMA.S_mo_359947

/-- Locally constant integer functions on `U` vanishing on `Z`. -/
def Sub (X : Type) [TopologicalSpace X] (Z : Set X) (U : Set X) : AddSubgroup (U → ℤ) where
  carrier := {f | (∀ x : U, ∃ O : Set X, IsOpen O ∧ x.1 ∈ O ∧ ∀ y : U, y.1 ∈ O → f y = f x) ∧
    ∀ x : U, x.1 ∈ Z → f x = 0}
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    refine ⟨fun x => ?_, fun x hx => by simp [hf0 x hx, hg0 x hx]⟩
    obtain ⟨O1, o1, m1, c1⟩ := hf x
    obtain ⟨O2, o2, m2, c2⟩ := hg x
    exact ⟨O1 ∩ O2, o1.inter o2, ⟨m1, m2⟩, fun y hy => by simp [c1 y hy.1, c2 y hy.2]⟩
  zero_mem' := ⟨fun x => ⟨Set.univ, isOpen_univ, trivial, fun y _ => rfl⟩, fun x _ => rfl⟩
  neg_mem' := by
    rintro f ⟨hf, hf0⟩
    refine ⟨fun x => ?_, fun x hx => by simp [hf0 x hx]⟩
    obtain ⟨O1, o1, m1, c1⟩ := hf x
    exact ⟨O1, o1, m1, fun y hy => by simp [c1 y hy]⟩

lemma mem_iff {X : Type} [TopologicalSpace X] {Z U : Set X} {f : U → ℤ} :
    f ∈ Sub X Z U ↔
      ((∀ x : U, ∃ O : Set X, IsOpen O ∧ x.1 ∈ O ∧ ∀ y : U, y.1 ∈ O → f y = f x) ∧
        ∀ x : U, x.1 ∈ Z → f x = 0) := Iff.rfl

/-- The sheaf of locally constant integer functions vanishing on `Z`. -/
abbrev Sh (X : Type) [TopologicalSpace X] (Z : Set X) : AbPresheaf X where
  sect U := Sub X Z U
  instAddCommGroup U := inferInstance
  res {U V} h :=
    { toFun := fun f => (⟨fun y => f.1 ⟨y.1, h y.2⟩, mem_iff.2 ⟨fun x => by
          obtain ⟨O, o, m, c⟩ := (mem_iff.1 f.2).1 ⟨x.1, h x.2⟩
          exact ⟨O, o, m, fun y hy => c ⟨y.1, h y.2⟩ hy⟩,
          fun x hx => (mem_iff.1 f.2).2 ⟨x.1, h x.2⟩ hx⟩⟩ : Sub X Z V)
      map_zero' := rfl
      map_add' := fun f g => rfl }
  res_id U s := rfl
  res_comp hVU hWV s := rfl

lemma isSheaf (X : Type) [TopologicalSpace X] (Z : Set X) : IsSheaf (Sh X Z) := by
  intro U hU ι V hV hcov
  subst hcov
  constructor
  · intro s t h
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 x.2
    have := congrArg (fun r : Sub X Z (V i) => r.1 ⟨x.1, hi⟩) (h i)
    exact this
  · intro s hs
    have hmem : ∀ x : (⋃ i, V i : Set X), ∃ i, x.1 ∈ V i := fun x => Set.mem_iUnion.1 x.2
    choose idx hidx using hmem
    have key : ∀ (x : (⋃ i, V i : Set X)) (i : ι) (hi : x.1 ∈ V i),
        (s (idx x)).1 ⟨x.1, hidx x⟩ = (s i).1 ⟨x.1, hi⟩ := by
      intro x i hi
      have := congrArg (fun r : Sub X Z (V (idx x) ∩ V i) => r.1 ⟨x.1, ⟨hidx x, hi⟩⟩)
        (hs (idx x) i)
      exact this
    refine ⟨(⟨fun x => (s (idx x)).1 ⟨x.1, hidx x⟩, mem_iff.2 ⟨fun x => ?_, fun x hx =>
      (mem_iff.1 (s (idx x)).2).2 ⟨x.1, hidx x⟩ hx⟩⟩ : Sub X Z (⋃ i, V i)), fun i => ?_⟩
    · obtain ⟨O, o, m, c⟩ := (mem_iff.1 (s (idx x)).2).1 ⟨x.1, hidx x⟩
      refine ⟨O ∩ V (idx x), o.inter (hV _), ⟨m, hidx x⟩, fun y hy => ?_⟩
      show (s (idx y)).1 ⟨y.1, hidx y⟩ = (s (idx x)).1 ⟨x.1, hidx x⟩
      rw [key y (idx x) hy.2]
      exact c ⟨y.1, hy.2⟩ hy.1
    · apply Subtype.ext
      funext y
      exact key ⟨y.1, Set.mem_iUnion.2 ⟨i, y.2⟩⟩ i y.2

lemma isSub (X : Type) [TopologicalSpace X] (Z : Set X) : IsSubsheaf (Sh X Z) (Sh X ∅) := by
  refine ⟨isSheaf X Z, isSheaf X ∅, fun U =>
    { toFun := fun f => (⟨f.1, mem_iff.2 ⟨(mem_iff.1 f.2).1,
        fun x hx => (Set.notMem_empty _ hx).elim⟩⟩ : Sub X ∅ U)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }, ?_, ?_⟩
  · intro U _ f g h
    apply Subtype.ext
    exact congrArg (fun r : Sub X ∅ U => r.1) h
  · intro U V h s
    rfl

lemma lcF (X : Type) [TopologicalSpace X] : IsLocallyConstant (Sh X ∅) := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, ℤ, inferInstance, fun V _ _ =>
    { toFun := fun f => Subtype.mk f.1 (mem_iff.1 f.2).1
      invFun := fun g => (⟨Subtype.val g, mem_iff.2 ⟨Subtype.property g,
        fun x hx => (Set.notMem_empty _ hx).elim⟩⟩ : Sub X ∅ V)
      left_inv := fun f => rfl
      right_inv := fun g => rfl }, ?_⟩
  intro U V hUW hU hV hVU s y
  rfl

lemma open_false {O : Set Prop} (o : IsOpen O) (m : False ∈ O) : O = Set.univ := by
  have h : O ∈ nhds False := o.mem_nhds m
  rw [nhds_false] at h
  exact Filter.mem_top.1 h

lemma notLC : ¬ IsLocallyConstant (Sh Prop {False}) := by
  intro h
  obtain ⟨W, hW, hxW, A, instA, e, -⟩ := h False
  have hWu : W = Set.univ := open_false hW hxW
  subst hWu
  have z : ∀ (s : Sub Prop {False} Set.univ) (x : (Set.univ : Set Prop)), s.1 x = 0 := by
    intro s x
    obtain ⟨O, o, m, c⟩ := (mem_iff.1 s.2).1 ⟨False, trivial⟩
    have hO : O = Set.univ := open_false o m
    rw [c x (by rw [hO]; trivial)]
    exact (mem_iff.1 s.2).2 ⟨False, trivial⟩ rfl
  have h1 : ∀ s t : Sub Prop {False} Set.univ, s = t := by
    intro s t
    apply Subtype.ext
    funext x
    rw [z s x, z t x]
  have hA : ∀ a b : A, a = b := by
    intro a b
    let E := e Set.univ (Set.subset_univ _) isOpen_univ
    have h2 : ∀ c d : LocConst Prop A Set.univ, c = d := fun c d =>
      E.symm.injective (h1 (E.symm c) (E.symm d))
    have h3 := h2 (Subtype.mk (fun _ => a) (fun x => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩))
      (Subtype.mk (fun _ => b) (fun x => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩))
    exact congrFun (congrArg Subtype.val h3) ⟨False, trivial⟩
  let E := e {True} (Set.subset_univ _) isOpen_singleton_true
  have hE : ∀ s t : Sub Prop {False} {True}, s = t := by
    intro s t
    apply E.injective
    apply Subtype.ext
    funext y
    exact hA _ _
  have h4 := hE ⟨fun _ => 1, mem_iff.2
    ⟨fun x => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩,
      fun x hx => (true_ne_false (x.2.symm.trans hx)).elim⟩⟩ 0
  have h5 := congrFun (congrArg Subtype.val h4) ⟨True, rfl⟩
  exact one_ne_zero h5

end OMA.P_mo_359947

open OMA.S_mo_359947 OMA.P_mo_359947 in
/-- On the Sierpinski space, locally constant integer functions vanishing at the closed point form a subsheaf of the constant sheaf that is not locally constant (zero global sections but nonzero sections on the open point). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359947.main) := by
  intro h
  exact notLC (h Prop (Sh Prop {False}) (Sh Prop ∅) (isSub Prop {False}) (lcF Prop))
