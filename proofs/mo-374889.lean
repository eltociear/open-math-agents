import OMAStatements.S_mo_374889
import Mathlib

namespace OMA.P_mo_374889
open OMA.S_mo_374889

theorem qexact {α : Type} {r : α → α → Prop} (h : Equivalence r) {a b : α}
    (e : Quot.mk r a = Quot.mk r b) : r a b :=
  (Equivalence.eqvGen_iff h).1 (Quot.eqvGen_exact e)

theorem diffeoEquiv (S : SmoothingSystem) : Equivalence (Diffeo S) where
  refl s := ⟨S.one, S.one_act s⟩
  symm := by
    rintro s₁ s₂ ⟨g, hg⟩
    refine ⟨S.inv g, ?_⟩
    rw [← hg, ← S.mul_act, S.inv_mul, S.one_act]
  trans := by
    rintro s₁ s₂ s₃ ⟨g, hg⟩ ⟨h, hh⟩
    refine ⟨S.mul h g, ?_⟩
    rw [S.mul_act, hg, hh]

theorem concEquiv (S : SmoothingSystem) : Equivalence S.Concordant where
  refl := S.conc_refl
  symm := S.conc_symm _ _
  trans := S.conc_trans _ _ _

theorem drev (S : SmoothingSystem) (R : OrientationReversal S) {x y : S.Smooth}
    (h : Diffeo S x y) : Diffeo S (R.rev x) (R.rev y) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := R.rev_diffeo g x
  exact ⟨g', by rw [hg', hg]⟩

theorem unEquiv (S : SmoothingSystem) (R : OrientationReversal S) :
    Equivalence (UnorientedDiffeo S R) where
  refl s := Or.inl ((diffeoEquiv S).refl s)
  symm := by
    rintro a b (h | h)
    · exact Or.inl ((diffeoEquiv S).symm h)
    · have := drev S R h
      rw [R.rev_involution] at this
      exact Or.inr ((diffeoEquiv S).symm this)
  trans := by
    rintro a b c (h1 | h1) (h2 | h2)
    · exact Or.inl ((diffeoEquiv S).trans h1 h2)
    · exact Or.inr ((diffeoEquiv S).trans (drev S R h1) h2)
    · exact Or.inr ((diffeoEquiv S).trans h1 h2)
    · have := drev S R h1
      rw [R.rev_involution] at this
      exact Or.inl ((diffeoEquiv S).trans this h2)

theorem part1 (S : SmoothingSystem) (hHC : HCobordism S) :
    (∀ d : DiffeoClasses S, ∃ c : ConcClasses S, concToDiffeo S hHC c = d) ∧
    (∀ c₁ c₂ : ConcClasses S,
      concToDiffeo S hHC c₁ = concToDiffeo S hHC c₂ ↔
        ∃ m : TopMCG S, mcgAct S m c₁ = c₂) := by
  refine ⟨?_, ?_⟩
  · intro d
    induction d using Quot.ind with
    | _ s => exact ⟨Quot.mk _ s, rfl⟩
  · intro c₁ c₂
    induction c₁ using Quot.ind with
    | _ s₁ =>
    induction c₂ using Quot.ind with
    | _ s₂ =>
    constructor
    · intro h
      obtain ⟨g, hg⟩ := qexact (diffeoEquiv S) h
      refine ⟨Quot.mk _ g, ?_⟩
      show Quot.mk _ (S.act g s₁) = _
      rw [hg]
    · rintro ⟨m, hm⟩
      induction m using Quot.ind with
      | _ g =>
      have hm' : Quot.mk S.Concordant (S.act g s₁) = Quot.mk _ s₂ := hm
      have := congrArg (concToDiffeo S hHC) hm'
      change Quot.mk (Diffeo S) (S.act g s₁) = Quot.mk (Diffeo S) s₂ at this
      show Quot.mk (Diffeo S) s₁ = Quot.mk (Diffeo S) s₂
      rw [← this]
      exact Quot.sound ⟨g, rfl⟩

theorem part2 (S : SmoothingSystem) (hHC : HCobordism S) (ht : TrivialTopMCG S) :
    (∀ s₁ s₂ : S.Smooth, S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂) ∧
      IsBijective (concToDiffeo S hHC) := by
  have key : ∀ s₁ s₂ : S.Smooth, S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂ := by
    intro s₁ s₂
    refine ⟨hHC _ _, ?_⟩
    rintro ⟨g, hg⟩
    rw [← hg]
    exact S.conc_of_topConc g s₁ (ht g)
  refine ⟨key, ?_, (part1 S hHC).1⟩
  intro c₁ c₂
  induction c₁ using Quot.ind with
  | _ s₁ =>
  induction c₂ using Quot.ind with
  | _ s₂ =>
  intro h
  exact Quot.sound ((key _ _).2 (qexact (diffeoEquiv S) h))

theorem part3 (S : SmoothingSystem) (hHC : HCobordism S) (ht : TrivialTopMCG S) :
    (∀ k : Nat, HasCard (DiffeoClasses S) k → HasCard (ConcClasses S) k) ∧
    (∀ (R : OrientationReversal S) (k : Nat),
      IsFiniteCovered (UnorientedDiffeoClasses S R) k →
        IsFiniteCovered (ConcClasses S) (2 * k)) := by
  obtain ⟨key, hinj, hsurj⟩ := part2 S hHC ht
  refine ⟨?_, ?_⟩
  · rintro k ⟨e, einj, esurj⟩
    refine ⟨fun i => Classical.choose (hsurj (e i)), ?_, ?_⟩
    · intro i j hij
      apply einj
      rw [← Classical.choose_spec (hsurj (e i)), ← Classical.choose_spec (hsurj (e j))]
      exact congrArg _ hij
    · intro c
      obtain ⟨i, hi⟩ := esurj (concToDiffeo S hHC c)
      refine ⟨i, hinj _ _ ?_⟩
      rw [Classical.choose_spec (hsurj (e i)), hi]
  · rintro R k ⟨f, hf⟩
    show ∃ g : Fin (2 * k) → Quot S.Concordant, ∀ x, ∃ i, g i = x
    let rep : Fin k → S.Smooth := fun i => Quot.out (f i)
    refine ⟨fun j => Quot.mk _ (if h : j.val < k then rep ⟨j.val, h⟩
      else R.rev (rep ⟨j.val - k, by omega⟩)), ?_⟩
    intro c
    induction c using Quot.ind with
    | _ s =>
    obtain ⟨i, hi⟩ := hf (Quot.mk _ s)
    have hq : Quot.mk (UnorientedDiffeo S R) (rep i) = Quot.mk _ s := by
      rw [← hi]; exact Quot.out_eq _
    rcases qexact (unEquiv S R) hq with h | h
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      dsimp only
      rw [dif_pos i.isLt]
      exact Quot.sound ((key _ _).2 h)
    · refine ⟨⟨k + i.val, by omega⟩, ?_⟩
      have h1 : ¬ (k + i.val < k) := by omega
      dsimp only
      rw [dif_neg h1]
      have e : (⟨k + i.val - k, by omega⟩ : Fin k) = i := by ext; simp
      exact (congrArg (fun j => Quot.mk S.Concordant (R.rev (rep j))) e).trans
        (Quot.sound ((key _ _).2 h))

def S4 : SmoothingSystem where
  Smooth := Fin 28
  Homeo := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl
  act _ s := s
  one_act _ := rfl
  mul_act _ _ _ := rfl
  IsTopConcordant _ := True
  topConc_one := trivial
  topConc_mul _ _ _ _ := trivial
  topConc_inv _ _ := trivial
  topConc_conj _ _ _ := trivial
  Concordant := Eq
  conc_refl _ := rfl
  conc_symm _ _ h := h.symm
  conc_trans _ _ _ h1 h2 := h1.trans h2
  conc_of_topConc _ _ _ := rfl
  conc_act _ _ _ h := h

def R4 : OrientationReversal S4 where
  rev := fun s : Fin 28 => -s
  rev_involution := fun s : Fin 28 => neg_neg s
  rev_conc := fun s₁ s₂ (h : s₁ = s₂) => by subst h; rfl
  rev_diffeo := fun _ _ => ⟨(), rfl⟩

theorem cover15 : ∀ s : Fin 28, ∃ i : Fin 15,
    (Fin.castLE (by norm_num) i : Fin 28) = s ∨ -(Fin.castLE (by norm_num) i : Fin 28) = s := by
  decide

def S5 : SmoothingSystem where
  Smooth := Bool
  Homeo := Bool
  one := false
  mul a b := xor a b
  inv a := a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide
  act g s := xor g s
  one_act := by decide
  mul_act := by decide
  IsTopConcordant g := g = false
  topConc_one := rfl
  topConc_mul := by decide
  topConc_inv := by decide
  topConc_conj := by decide
  Concordant := Eq
  conc_refl _ := rfl
  conc_symm _ _ h := h.symm
  conc_trans _ _ _ h1 h2 := h1.trans h2
  conc_of_topConc := by decide
  conc_act _ _ _ h := by rw [h]

end OMA.P_mo_374889

open OMA.S_mo_374889 OMA.P_mo_374889 in
/-- Everything is elementary quotient bookkeeping; the benchmark is Fin 28 with trivial action and
negation as orientation reversal, and the counterexample is Bool acting on itself by xor. -/
theorem OMA.solution : type_of% @OMA.S_mo_374889.main := by
  refine ⟨part1, fun S hHC ht => part2 S hHC ht, fun S hHC ht => part3 S hHC ht, ?_, ?_⟩
  · refine ⟨S4, R4, fun _ _ h => ⟨(), h⟩, fun _ => trivial, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i => Quot.mk _ i, ?_, ?_⟩
      · intro i j h
        exact qexact (concEquiv S4) h
      · intro c
        induction c using Quot.ind with
        | _ s => exact ⟨s, rfl⟩
    · refine ⟨fun i => Quot.mk _ i, ?_, ?_⟩
      · intro i j h
        obtain ⟨_, hg⟩ := qexact (diffeoEquiv S4) h
        exact hg
      · intro c
        induction c using Quot.ind with
        | _ s => exact ⟨s, rfl⟩
    · refine ⟨fun i => Quot.mk _ (Fin.castLE (by norm_num) i : Fin 28), ?_⟩
      intro c
      induction c using Quot.ind with
      | _ s =>
      obtain ⟨i, hi | hi⟩ := cover15 s
      · exact ⟨i, Quot.sound (Or.inl ⟨(), hi⟩)⟩
      · exact ⟨i, Quot.sound (Or.inr ⟨(), hi⟩)⟩
    · refine ⟨(1 : Fin 28), (27 : Fin 28), Or.inr ⟨(), show (-(1 : Fin 28)) = 27 by decide⟩, ?_⟩
      show ¬ ((1 : Fin 28) = 27)
      decide
  · refine ⟨S5, fun a b (h : a = b) => ⟨false, by subst h; show xor false a = a; cases a <;> rfl⟩, fun h => absurd (h true) (by intro h; cases h), ?_⟩
    exact ⟨false, true, ⟨true, rfl⟩, by intro h; cases h⟩
