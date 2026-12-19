import OMAStatements.S_mo_324598

namespace OMA.P_mo_324598
open OMA.S_mo_324598

theorem step {X Y : Type} (R : Rules X Y)
    (A B : Nat → X → Prop) (T : Nat → Y → Prop) (f : X → Y)
    (hAB : ∀ i, Sub (A i) (B i))
    (hA : ∀ i, Sub (A i) (A (i+1)))
    (hB : ∀ i, Sub (B i) (B (i+1)))
    (hT : ∀ i, Sub (T i) (T (i+1)))
    (hI : ∀ i x, A (i+1) x → B i x → A i x)
    (htr : ∀ i, R.trivial (A i) (B i)) (hk : ∀ i, R.kan (T i))
    (hg : ∀ i, R.good (A i) (T i) f) (i : Nat) (g : X → Y)
    (hgi : R.good (B i) (T i) g ∧ Agree (A i) g f) :
    ∃ g' : X → Y, (R.good (B (i+1)) (T (i+1)) g' ∧ Agree (A (i+1)) g' f) ∧
      Agree (B i) g' g := by
  obtain ⟨h, hh, hhA, hhB⟩ := R.glue (A (i+1)) (B i) (T (i+1)) f g (hg (i+1))
    (R.widen _ _ _ _ hgi.1 (hT i)) (fun x hx1 hx2 => (hgi.2 x (hI i x hx1 hx2)).symm)
  have t1 : R.trivial (A (i+1)) (union (A (i+1)) (B i)) :=
    R.cobase (A i) (A (i+1)) (B i) (htr i) (hA i) (fun x h1 h2 => hI i x h1 h2)
  have t2 : R.trivial (union (A (i+1)) (B i)) (B (i+1)) :=
    R.cancel _ _ _ t1 (htr (i+1)) (fun x hx => hx.elim (hAB (i+1) x) (hB i x))
  obtain ⟨g', hg', hag⟩ := R.fill _ _ _ _ t2 (hk (i+1)) hh
  refine ⟨g', ⟨hg', fun x hx => (hag x (Or.inl hx)).trans (hhA x hx)⟩,
    fun x hx => (hag x (Or.inr hx)).trans (hhB x hx)⟩

end OMA.P_mo_324598

/-- Build g recursively: glue f on A(i+1) with g i on B i, use cobase and cancel to see the union → B(i+1) is trivial, then fill. -/
theorem OMA.solution : type_of% @OMA.S_mo_324598.main := by
  intro X Y R A B T f hAB hA hB hT hI htr hk hg
  have h0 : ∃ g, R.good (B 0) (T 0) g ∧ OMA.S_mo_324598.Agree (A 0) g f :=
    R.fill _ _ _ _ (htr 0) (hk 0) (hg 0)
  let P : Nat → (X → Y) → Prop := fun i g =>
    R.good (B i) (T i) g ∧ OMA.S_mo_324598.Agree (A i) g f
  let s : (i : Nat) → {g : X → Y // P i g} := fun i => Nat.rec
    (motive := fun i => {g : X → Y // P i g})
    ⟨Classical.choose h0, Classical.choose_spec h0⟩
    (fun i ih => ⟨Classical.choose (OMA.P_mo_324598.step R A B T f hAB hA hB hT hI htr hk hg i
        ih.1 ih.2),
      (Classical.choose_spec (OMA.P_mo_324598.step R A B T f hAB hA hB hT hI htr hk hg i
        ih.1 ih.2)).1⟩) i
  refine ⟨fun i => (s i).1, fun i => ⟨(s i).2.1, (s i).2.2, ?_⟩⟩
  exact (Classical.choose_spec (OMA.P_mo_324598.step R A B T f hAB hA hB hT hI htr hk hg i
        (s i).1 (s i).2)).2
