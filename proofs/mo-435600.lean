import OMAStatements.S_mo_435600
/-- Injectivity: promotion keeps the data fields. Terminal: all data into `unitCat` is `PUnit`.
Non-fullness: for `C = 1` and the one-object category `(ℕ, +)`, the identity 1-cell has a modification
with component `n` for each `n`, and `0 ≠ 1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_435600.main := by
  open OMA.S_mo_435600 in
  have hFun : ∀ {X : SmallCat} (F G : Functor X unitCat), F = G := by
    intro X F G
    cases F with
    | mk o1 m1 _ _ =>
      cases G with
      | mk o2 m2 _ _ =>
        have h1 : o1 = o2 := funext fun _ => rfl
        subst h1
        have h2 : @m1 = @m2 := by funext a b f; rfl
        subst h2
        rfl
  have hNT : ∀ {X : SmallCat} {F G : Functor X unitCat} (s t : NatTrans F G), s = t := by
    intro X F G s t
    cases s with
    | mk a1 _ =>
      cases t with
      | mk a2 _ =>
        have h1 : a1 = a2 := funext fun _ => rfl
        subst h1
        rfl
  have hNI : ∀ {X : SmallCat} {F G : Functor X unitCat} (s t : NatIso F G), s = t := by
    intro X F G s t
    cases s with
    | mk h1 i1 _ _ =>
      cases t with
      | mk h2 i2 _ _ =>
        cases hNT h1 h2; cases hNT i1 i2; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C F₁ F₂ h
    cases F₁ with
    | mk f1 r1 _ _ =>
      cases F₂ with
      | mk f2 r2 _ _ =>
        simp only [promote, IndexedCat.mk.injEq] at h
        obtain ⟨rfl, h2, -⟩ := h
        have h3 : @r1 = @r2 := eq_of_heq h2
        subst h3
        rfl
  · intro C F G η₁ η₂ h
    cases η₁; cases η₂
    simp only [promoteNat] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · intro C P
    have hPN : ∀ (η θ : PseudoNat P (promote (termStrict C))), η = θ := by
      intro η θ
      cases η with
      | mk c1 n1 =>
        cases θ with
        | mk c2 n2 =>
          have hc : c1 = c2 := funext fun x => hFun (c1 x) (c2 x)
          subst hc
          have hn : @n1 = @n2 := by
            funext x y f
            exact hNI _ _
          subst hn
          rfl
    refine ⟨⟨?_, trivial, fun θ _ => hPN θ _⟩, fun η θ => ⟨?_, trivial, fun m _ => ?_⟩⟩
    · exact
        { comp := fun x =>
            { obj := fun _ => PUnit.unit, map := fun _ => PUnit.unit,
              map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
          nat := fun f =>
            { hom := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              inv := { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
              hom_inv := fun _ => rfl, inv_hom := fun _ => rfl } }
    · exact
        { app := fun x => { app := fun _ => PUnit.unit, naturality := fun _ => rfl }
          compat := fun _ _ => rfl }
    · cases m with
      | mk a1 _ =>
        have : @a1 = fun x => { app := fun _ => PUnit.unit, naturality := fun _ => rfl } :=
          funext fun x => hNT _ _
        subst this
        rfl
  · let M : SmallCat :=
      { Obj := PUnit, Hom := fun _ _ => Nat, id := fun _ => 0, comp := fun f g => f + g,
        id_comp := fun f => Nat.zero_add f, comp_id := fun f => Nat.add_zero f,
        assoc := fun f g h => Nat.add_assoc f g h }
    let F : StrictCatFunctor unitCat :=
      { fiber := fun _ => M, reidx := fun _ => idFunctor M,
        reidx_id := fun _ => rfl, reidx_comp := fun _ _ => rfl }
    let mk : Nat → Modification (promoteNat (idStrictNat F)) (promoteNat (idStrictNat F)) :=
      fun n =>
        { app := fun _ => { app := fun _ => n, naturality := fun f => Nat.add_comm f n }
          compat := fun _ _ => Nat.add_comm 0 n }
    refine ⟨unitCat, F, mk 0, mk 1, fun h => ?_⟩
    have := congrArg (fun m => (m.app PUnit.unit).app PUnit.unit) h
    exact Nat.zero_ne_one this
