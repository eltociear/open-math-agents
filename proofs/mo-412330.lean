import OMAStatements.S_mo_412330
import Mathlib.Tactic
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Order

open TopologicalSpace

namespace OMA.P_mo_412330

theorem fin_lemma {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (M : I → Type*) [∀ i, Zero (M i)]
    (ψ : ∀ {i j : I}, i ≤ j → M i → M j)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (v : M i),
      ψ (hij.trans hjk) v = ψ hjk (ψ hij v))
    (hzero : ∀ {i j : I} (hij : i ≤ j), ψ hij 0 = 0)
    (i : I) (G : Finset (M i))
    (hG : ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, ψ hij g = 0) → ∀ v : M i, ψ hij v = 0)
    (hv : ∀ v : M i, ∃ j : I, ∃ hij : i ≤ j, ψ hij v = 0) :
    ∃ j : I, ∃ hij : i ≤ j, ∀ v : M i, ψ hij v = 0 := by
  classical
  have key : ∀ S : Finset (M i), ∃ j : I, ∃ hij : i ≤ j, ∀ g ∈ S, ψ hij g = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨i, le_refl i, by simp⟩
    | insert a S ha ih =>
      obtain ⟨j, hij, hj⟩ := ih
      obtain ⟨k, hik, hk⟩ := hv a
      obtain ⟨l, hjl, hkl⟩ := directed_of (· ≤ ·) j k
      refine ⟨l, hij.trans hjl, ?_⟩
      intro g hg
      rw [Finset.mem_insert] at hg
      rcases hg with rfl | hg
      · have : ψ (hik.trans hkl) g = 0 := by rw [hcomp hik hkl, hk, hzero]
        exact this
      · rw [hcomp hij hjl, hj g hg, hzero]
  obtain ⟨j, hij, hj⟩ := key G
  exact ⟨j, hij, hG hij hj⟩

theorem noeth {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (F : I → X → Type*) [∀ i x, Zero (F i x)]
    (φ : ∀ {i j : I}, i ≤ j → ∀ x : X, F i x → F j x)
    (hgen : ∀ Z : Set X, IsClosed Z → IsIrreducible Z → ∃ η ∈ Z, closure ({η} : Set X) = Z)
    (hcomp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : X) (v : F i x),
      φ (hij.trans hjk) x v = φ hjk x (φ hij x v))
    (hzero : ∀ {i j : I} (hij : i ≤ j) (x : X), φ hij x 0 = 0)
    (hfin : ∀ (i : I) (x : X), ∃ G : Finset (F i x),
      ∀ {j : I} (hij : i ≤ j), (∀ g ∈ G, φ hij x g = 0) → ∀ v : F i x, φ hij x v = 0)
    (hspread : ∀ {i j : I} (hij : i ≤ j) (Z : Set X) (η : X),
      IsClosed Z → IsIrreducible Z → η ∈ Z → closure ({η} : Set X) = Z →
      (∀ v : F i η, φ hij η v = 0) →
      ∃ U : Set X, IsOpen U ∧ η ∈ U ∧ ∀ x ∈ Z ∩ U, ∀ v : F i x, φ hij x v = 0)
    (hvan : ∀ (x : X) (i : I) (v : F i x), ∃ j : I, ∃ hij : i ≤ j, φ hij x v = 0)
    (i : I) (Z : Closeds X) :
    ∃ j : I, ∃ hij : i ≤ j, ∀ x ∈ (Z : Set X), ∀ v : F i x, φ hij x v = 0 := by
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
    by_cases hne : (Z : Set X).Nonempty
    swap
    · exact ⟨i, le_refl i, fun x hx => absurd ⟨x, hx⟩ hne⟩
    by_cases hirr : IsPreirreducible (Z : Set X)
    · have hI : IsIrreducible (Z : Set X) := ⟨hne, hirr⟩
      obtain ⟨η, hηZ, hcl⟩ := hgen Z Z.isClosed hI
      obtain ⟨G, hG⟩ := hfin i η
      obtain ⟨j, hij, hj⟩ := fin_lemma (fun j => F j η) (fun {a b} h => φ h η)
        (fun hij hjk v => hcomp hij hjk η v) (fun hij => hzero hij η) i G
        (fun hij h => hG hij h) (fun v => hvan η i v)
      obtain ⟨U, hU, hηU, hUv⟩ := hspread hij Z η Z.isClosed hI hηZ hcl hj
      let Z' : Closeds X := ⟨(Z : Set X) ∩ Uᶜ, Z.isClosed.inter hU.isClosed_compl⟩
      have hlt : Z' < Z := by
        have hle : (Z' : Set X) ⊆ (Z : Set X) :=
          fun x hx => (show x ∈ (Z : Set X) ∩ Uᶜ from hx).1
        refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp hle) ?_
        intro h
        have : η ∈ (Z' : Set X) := by rw [h]; exact hηZ
        exact this.2 hηU
      obtain ⟨j', hij', hj'⟩ := ih Z' hlt
      obtain ⟨l, hjl, hj'l⟩ := directed_of (· ≤ ·) j j'
      refine ⟨l, hij.trans hjl, fun x hx v => ?_⟩
      by_cases hxU : x ∈ U
      · rw [hcomp hij hjl, hUv x ⟨hx, hxU⟩ v, hzero]
      · have : φ (hij'.trans hj'l) x v = 0 := by
          rw [hcomp hij' hj'l, hj' x ⟨hx, hxU⟩ v, hzero]
        exact this
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      push Not at hirr
      obtain ⟨z1, z2, h1, h2, hsub, hn1, hn2⟩ := hirr
      let Z1 : Closeds X := ⟨(Z : Set X) ∩ z1, Z.isClosed.inter h1⟩
      let Z2 : Closeds X := ⟨(Z : Set X) ∩ z2, Z.isClosed.inter h2⟩
      have hlt1 : Z1 < Z := by
        have hle : (Z1 : Set X) ⊆ (Z : Set X) :=
          fun x hx => (show x ∈ (Z : Set X) ∩ z1 from hx).1
        refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp hle) ?_
        intro h
        apply hn1
        intro x hx
        have : x ∈ (Z1 : Set X) := by rw [h]; exact hx
        exact this.2
      have hlt2 : Z2 < Z := by
        have hle : (Z2 : Set X) ⊆ (Z : Set X) :=
          fun x hx => (show x ∈ (Z : Set X) ∩ z2 from hx).1
        refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp hle) ?_
        intro h
        apply hn2
        intro x hx
        have : x ∈ (Z2 : Set X) := by rw [h]; exact hx
        exact this.2
      obtain ⟨j1, hij1, hj1⟩ := ih Z1 hlt1
      obtain ⟨j2, hij2, hj2⟩ := ih Z2 hlt2
      obtain ⟨l, h1l, h2l⟩ := directed_of (· ≤ ·) j1 j2
      refine ⟨l, hij1.trans h1l, fun x hx v => ?_⟩
      rcases hsub hx with hx1 | hx2
      · rw [hcomp hij1 h1l, hj1 x ⟨hx, hx1⟩ v, hzero]
      · have : φ (hij2.trans h2l) x v = 0 := by
          rw [hcomp hij2 h2l, hj2 x ⟨hx, hx2⟩ v, hzero]
        exact this

/-- Fibre type over the Sierpinski space: trivial over `False`, two points over `True`. -/
def Fib (p : Prop) : Type := {b : Bool // b = true → p}

instance (p : Prop) : Zero (Fib p) := ⟨⟨false, fun h => absurd h Bool.false_ne_true⟩⟩

theorem fib_false {p : Prop} (hp : ¬ p) (v : Fib p) : v = 0 := by
  apply Subtype.ext
  show v.1 = false
  cases hv : v.1 with
  | false => rfl
  | true => exact absurd (v.2 hv) hp

/-- The nonzero point of the fibre over `True`. -/
def fibOne : Fib True := ⟨true, fun _ => trivial⟩

theorem fib_true_ne : fibOne ≠ (0 : Fib True) := by
  intro h
  have h2 : true = false := congrArg Subtype.val h
  exact Bool.noConfusion h2

theorem sierp_up {U : Set Prop} (hU : IsOpen U) (hF : False ∈ U) : True ∈ U := by
  have h : TopologicalSpace.GenerateOpen {{True}} U := hU
  clear hU
  induction h with
  | basic s hs =>
    rw [Set.mem_singleton_iff] at hs
    subst hs
    have : False = True := hF
    exact absurd trivial (this ▸ not_false)
  | univ => trivial
  | inter s t _ _ ihs iht => exact ⟨ihs hF.1, iht hF.2⟩
  | sUnion S _ ih =>
    obtain ⟨t, ht, hFt⟩ := hF
    exact ⟨t, ht, ih t ht hFt⟩

theorem closed_true {Z : Set Prop} (hZ : IsClosed Z) (hT : True ∈ Z) : Z = Set.univ := by
  have hF : False ∈ Z := by
    by_contra hF
    exact sierp_up hZ.isOpen_compl hF hT
  ext p
  simp only [Set.mem_univ, iff_true]
  by_cases hp : p
  · rw [eq_true hp]; exact hT
  · rw [eq_false hp]; exact hF

theorem closed_false : IsClosed ({False} : Set Prop) := by
  have : ({False} : Set Prop) = ({True} : Set Prop)ᶜ := by
    ext p
    simp only [Set.mem_singleton_iff, Set.mem_compl_iff]
    by_cases hp : p <;> simp [hp]
  rw [this]
  exact isOpen_singleton_true.isClosed_compl

end OMA.P_mo_412330

open OMA.P_mo_412330 in
/-- Finite generators are killed at a common stage by directedness; Noetherian induction over closed sets using generic points and spreading; the counterexample lives on the Sierpinski space with fibre nonzero only at the generic point. -/
theorem OMA.solution : type_of% @OMA.S_mo_412330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I _ _ M _ ψ hcomp hzero i G hG hv
    exact fin_lemma M ψ hcomp hzero i G hG hv
  · intro X _ _ I _ _ F _ φ hgen hcomp hzero hfin hspread hvan i
    obtain ⟨j, hij, hj⟩ := noeth F φ hgen hcomp hzero hfin hspread hvan i ⊤
    exact ⟨j, hij, fun x v => hj x (Set.mem_univ x) v⟩
  · refine ⟨Prop, inferInstance, inferInstance, Unit, inferInstance, inferInstance,
      fun _ p => Fib p, fun _ _ => inferInstance, fun _ _ v => v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Z hZ hI
      by_cases hT : True ∈ Z
      · refine ⟨True, hT, ?_⟩
        rw [closed_true hZ hT]
        exact closed_true isClosed_closure (subset_closure (Set.mem_singleton True))
      · obtain ⟨p, hp⟩ := hI.1
        have hpF : p = False := by
          by_cases h : p
          · rw [eq_true h] at hp; exact absurd hp hT
          · exact eq_false h
        subst hpF
        refine ⟨False, hp, ?_⟩
        rw [closed_false.closure_eq]
        ext q
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact hp
        · intro hq
          by_cases h : q
          · rw [eq_true h] at hq; exact absurd hq hT
          · exact eq_false h
    · intro i j k hij hjk x v
      rfl
    · intro i j hij x
      rfl
    · intro i x
      classical
      have hfin : Finite (Fib x) := (inferInstance : Finite {b : Bool // b = true → x})
      have : Fintype (Fib x) := Fintype.ofFinite _
      exact ⟨Finset.univ, fun hij h v => h v (Finset.mem_univ v)⟩
    · intro i j hij Z η hZ hI hηZ hcl hv
      by_cases h : η
      · exfalso
        have hη : η = True := eq_true h
        subst hη
        exact fib_true_ne (hv fibOne)
      · have hη : η = False := eq_false h
        subst hη
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
        rintro x ⟨hx, -⟩ v
        rw [← hcl, closed_false.closure_eq] at hx
        have hx' : x = False := hx
        subst hx'
        exact fib_false not_false v
    · intro x hx i v
      by_cases h : x
      · exfalso
        have hη : x = True := eq_true h
        subst hη
        have := closed_true hx (Set.mem_singleton True)
        have hF : False ∈ ({True} : Set Prop) := by rw [this]; exact Set.mem_univ _
        have : False = True := hF
        exact this ▸ trivial
      · exact fib_false h v
    · exact ⟨True, (), fibOne, fun j hij => fib_true_ne⟩
