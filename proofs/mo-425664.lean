import OMAStatements.S_mo_425664
import Mathlib

namespace OMA.P_mo_425664

open OMA.S_mo_425664

theorem eq_of_nonbase {J : IntervalData} {X : PointedType} {p q : J.I × X.carrier}
    (hq : ¬ IsSuspBase J X q)
    (h : Quot.mk (SuspRel J X) p = Quot.mk (SuspRel J X) q) : p = q := by
  let f : Quot (SuspRel J X) → Prop := Quot.lift (fun r => r = q) (by
    rintro a b (rfl | ⟨ha, hb⟩)
    · rfl
    · apply propext; constructor
      · rintro rfl; exact absurd ha hq
      · rintro rfl; exact absurd hb hq)
  have : f (Quot.mk _ q) := (rfl : q = q)
  rw [← h] at this
  exact this

theorem base_eq {J : IntervalData} {X : PointedType} {p : J.I × X.carrier}
    (hp : IsSuspBase J X p) : Quot.mk (SuspRel J X) p = suspPt J X :=
  Quot.sound (Or.inr ⟨hp, Or.inl rfl⟩)

theorem diag_tuple (J : IntervalData) (X : PointedType) (k : Nat)
    (p : J.I × (ConfStar X k).carrier) :
    IsConfStarTuple (ReducedSusp J X) k (suspDiagRaw J X k p) := by
  obtain ⟨t, ⟨xs, hxs⟩⟩ := p
  by_cases ht : t = J.i0 ∨ t = J.i1
  · right
    intro i
    apply base_eq
    rcases ht with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases hxs with hinj | hpt
    · left
      intro i j hij
      change Quot.mk (SuspRel J X) (t, xs i) = Quot.mk (SuspRel J X) (t, xs j) at hij
      apply hinj
      by_cases hj : xs j = X.pt
      · by_cases hi : xs i = X.pt
        · rw [hi, hj]
        · have := eq_of_nonbase (q := (t, xs i)) (by
            intro h; rcases h with h | h | h
            · exact ht (Or.inl h)
            · exact ht (Or.inr h)
            · exact hi h) hij.symm
          exact ((Prod.mk.inj this).2).symm
      · have := eq_of_nonbase (q := (t, xs j)) (by
          intro h; rcases h with h | h | h
          · exact ht (Or.inl h)
          · exact ht (Or.inr h)
          · exact hj h) hij
        exact (Prod.mk.inj this).2
    · right
      intro i
      exact base_eq (Or.inr (Or.inr (hpt i)))

theorem all_base (J : IntervalData) (X : PointedType) (k : Nat)
    (p : J.I × (ConfStar X k).carrier) (hp : IsSuspBase J (ConfStar X k) p) (i : Fin k) :
    Quot.mk (SuspRel J X) (p.1, p.2.val i) = suspPt J X := by
  apply base_eq
  rcases hp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    rw [h]
    rfl

def sigma (J : IntervalData) (X : PointedType) (k : Nat) :
    PointedMap (ReducedSusp J (ConfStar X k)) (ConfStar (ReducedSusp J X) k) where
  toFun := fun z => Quot.lift
    (fun p => (⟨suspDiagRaw J X k p, diag_tuple J X k p⟩ : (ConfStar (ReducedSusp J X) k).carrier))
    (by
      rintro p q (h | ⟨hp, hq⟩)
      · rw [h]
      · apply Subtype.ext
        funext i
        change Quot.mk (SuspRel J X) (p.1, p.2.val i) = Quot.mk (SuspRel J X) (q.1, q.2.val i)
        rw [all_base J X k p hp i, all_base J X k q hq i]) z
  map_pt := by
    apply Subtype.ext
    funext i
    rfl

theorem conf_one (X : PointedType) : PointedIso (ConfStar X 1) X := by
  refine ⟨⟨fun xs => xs.val 0, rfl⟩,
    ⟨fun x => ⟨fun _ => x, Or.inl (fun i j _ => Subsingleton.elim i j)⟩,
      Subtype.ext rfl⟩, ?_, ?_⟩
  · intro xs
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
  · intro x
    rfl

def fD (Y : Type) (o : Option Y) : Option (ClassicalConf Y 1) :=
  match o with
  | none => none
  | some y => some ⟨fun _ => y, fun i j _ => Subsingleton.elim i j⟩

def gD (Y : Type) (o : Option (ClassicalConf Y 1)) : Fin 1 → Option Y :=
  match o with
  | none => fun _ => none
  | some ys => fun i => some (ys.val i)

theorem gD_tuple (Y : Type) (o : Option (ClassicalConf Y 1)) :
    IsConfStarTuple (withDisjointPt Y) 1 (gD Y o) := by
  cases o with
  | none => right; intro i; rfl
  | some ys => left; intro i j h; exact ys.2 i j (Option.some_inj.mp h)

theorem gD_fD (Y : Type) (o : Option Y) : gD Y (fD Y o) 0 = o := by
  cases o <;> rfl

theorem conf_disj (Y : Type) :
    PointedIso (ConfStar (withDisjointPt Y) 1) (withDisjointPt (ClassicalConf Y 1)) := by
  refine ⟨⟨fun xs => fD Y (xs.val 0), rfl⟩, ⟨fun o => ⟨gD Y o, gD_tuple Y o⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨xs, hxs⟩
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i 0]
    exact gD_fD Y (xs 0)
  · rintro (_ | ys)
    · rfl
    · change fD Y (some (ys.val 0)) = some ys
      simp only [fD]
      congr 1
      apply Subtype.ext
      funext i
      rw [Subsingleton.elim i 0]

def yPt : (ConfStar (ReducedSusp I4 S0) 2).carrier :=
  ⟨fun i : Fin 2 => Quot.mk (SuspRel I4 S0) ((⟨i.val + 1, by omega⟩ : Fin 4), true), by
    left
    intro i j hij
    have := eq_of_nonbase (J := I4) (X := S0) (by
      intro h
      rcases h with h | h | h
      · have h' : j.val + 1 = 0 := congrArg Fin.val h
        omega
      · have h' : j.val + 1 = 3 := congrArg Fin.val h
        have := j.isLt
        have := i.isLt
        omega
      · exact Bool.noConfusion h) hij
    have h2 := congrArg (fun w : Fin 4 × Bool => w.1.val) this
    simp only at h2
    exact Fin.ext (by omega)⟩

end OMA.P_mo_425664

open OMA.P_mo_425664 OMA.S_mo_425664

/-- Descend the diagonal suspension map through the quotient (a non-base class is a
singleton), build the spectrum levelwise, write the k = 1 isomorphisms explicitly, and
show two distinct interior suspension coordinates are never in the diagonal image. -/
theorem OMA.solution : type_of% @OMA.S_mo_425664.main := by
  refine ⟨fun J X k => ⟨sigma J X k, fun _ _ => rfl⟩,
    fun J X k => ⟨⟨fun n => ConfStar (iterSusp J n X) k,
      fun n => sigma J (iterSusp J n X) k⟩, fun _ => rfl⟩,
    conf_one, conf_disj, ⟨?_, ?_⟩, ⟨sigma I4 S0 2, yPt, fun _ _ => rfl, ?_⟩⟩
  · refine ⟨⟨fun i : Fin 2 => if i = 0 then none else some (), Or.inl ?_⟩, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro h
      have := congrArg (fun w => w.val 1) h
      simp [ConfStar, withDisjointPt] at this
  · intro ys
    exact absurd (ys.2 0 1 (Subsingleton.elim _ _)) (by decide)
  · intro z hz
    obtain ⟨⟨t, xs⟩, rfl⟩ := Quot.exists_rep z
    have h0 := congrArg (fun w => w.val 0) hz
    have h1 := congrArg (fun w => w.val 1) hz
    change Quot.mk (SuspRel I4 S0) (t, xs.val 0) = Quot.mk (SuspRel I4 S0) (_, true) at h0
    change Quot.mk (SuspRel I4 S0) (t, xs.val 1) = Quot.mk (SuspRel I4 S0) (_, true) at h1
    have e0 := eq_of_nonbase (by simp [IsSuspBase, I4, S0, Fin.ext_iff]) h0
    have e1 := eq_of_nonbase (by simp [IsSuspBase, I4, S0, Fin.ext_iff]) h1
    have := (Prod.mk.inj e0).1.symm.trans (Prod.mk.inj e1).1
    exact absurd (congrArg (fun x : Fin 4 => x.val) this) (by decide)
