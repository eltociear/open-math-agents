import OMAStatements.S_mo_414787
import Mathlib

universe u1 u2 u3 u4

open FirstOrder Language OMA.S_mo_414787 in
/-- Universal part: terms are computed componentwise and every quantifier-free formula has eventually stable truth along the directed index set, so a universal sentence true at every stage holds in the limit. Existential part: over the empty language, `Option {n // i ≤ n}` with inclusions has a one-point limit while every stage satisfies `∃ x y, x ≠ y`. -/
theorem OMA.solution : type_of% @OMA.S_mo_414787.main.{u1, u2, u3, u4} := by
  constructor
  · intro L I _ _ _ S φ hφ hall
    -- componentwise term evaluation
    have hterm : ∀ {β : Type} (t : L.Term β) (w : β → InvLimit S) (i : I),
        (t.realize w).1 i = t.realize (fun b => (w b).1 i) := by
      intro β t w i
      induction t with
      | var b => rfl
      | func f ts ih =>
        show Structure.funMap f (fun k => ((ts k).realize w).1 i) = _
        simp only [Term.realize]
        congr 1
        funext k
        exact ih k
    have hassign : ∀ {n : ℕ} (v : Empty → InvLimit S) (xs : Fin n → InvLimit S) (j : I),
        (fun b => (Sum.elim v xs b).1 j) =
          Sum.elim (fun e => (v e).1 j) (fun k => (xs k).1 j) := by
      intro n v xs j
      funext b
      cases b <;> rfl
    -- stability of quantifier-free formulas
    have hstab : ∀ {n : ℕ} (ψ : L.BoundedFormula Empty n), ψ.IsQF →
        ∀ (v : Empty → InvLimit S) (xs : Fin n → InvLimit S), ∃ i0 : I, ∀ j, i0 ≤ j →
          (ψ.Realize (fun e => (v e).1 j) (fun k => (xs k).1 j) ↔ ψ.Realize v xs) := by
      intro n ψ hψ
      induction hψ with
      | falsum =>
        intro v xs
        obtain ⟨i0⟩ := ‹Nonempty I›
        exact ⟨i0, fun j _ => Iff.rfl⟩
      | of_isAtomic ha =>
        intro v xs
        cases ha with
        | equal t₁ t₂ =>
          simp only [BoundedFormula.realize_bdEqual]
          by_cases heq : t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)
          · obtain ⟨i0⟩ := ‹Nonempty I›
            refine ⟨i0, fun j _ => ?_⟩
            rw [← hassign, ← hterm, ← hterm, heq]
            simp
          · have : ∃ i0, (t₁.realize (Sum.elim v xs)).1 i0 ≠ (t₂.realize (Sum.elim v xs)).1 i0 := by
              by_contra hc
              push Not at hc
              exact heq (Subtype.ext (funext hc))
            obtain ⟨i0, hi0⟩ := this
            refine ⟨i0, fun j hj => ?_⟩
            rw [← hassign, ← hterm, ← hterm]
            simp only [heq, iff_false]
            intro hj'
            apply hi0
            rw [← (t₁.realize (Sum.elim v xs)).2 hj, ← (t₂.realize (Sum.elim v xs)).2 hj, hj']
        | rel R ts =>
          simp only [BoundedFormula.realize_rel]
          by_cases hr : Structure.RelMap R fun k => (ts k).realize (Sum.elim v xs)
          · obtain ⟨i0⟩ := ‹Nonempty I›
            refine ⟨i0, fun j _ => ?_⟩
            simp only [hr, iff_true]
            have := hr j
            simp only [hterm, hassign] at this
            exact this
          · have : ∃ i0, ¬ Structure.RelMap R
                (fun k => ((ts k).realize (Sum.elim v xs)).1 i0) := by
              by_contra hc
              push Not at hc
              exact hr hc
            obtain ⟨i0, hi0⟩ := this
            refine ⟨i0, fun j hj => ?_⟩
            simp only [hr, iff_false]
            intro hj'
            apply hi0
            have hm := (S.map hj).map_rel R _ hj'
            have e : ((S.map hj) ∘ fun k => (ts k).realize
                (Sum.elim (fun e => (v e).1 j) fun k => (xs k).1 j)) =
                fun k => ((ts k).realize (Sum.elim v xs)).1 i0 := by
              funext k
              simp only [Function.comp, ← hassign, ← hterm]
              exact ((ts k).realize (Sum.elim v xs)).2 hj
            rw [e] at hm
            exact hm
      | imp h₁ h₂ ih₁ ih₂ =>
        intro v xs
        obtain ⟨i1, hi1⟩ := ih₁ v xs
        obtain ⟨i2, hi2⟩ := ih₂ v xs
        obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) i1 i2
        refine ⟨k, fun j hj => ?_⟩
        simp only [BoundedFormula.realize_imp]
        rw [hi1 j (le_trans hk1 hj), hi2 j (le_trans hk2 hj)]
    have huniv : ∀ {n : ℕ} (ψ : L.BoundedFormula Empty n), ψ.IsUniversal →
        (∀ i (v' : Empty → S.obj i) (ys : Fin n → S.obj i), ψ.Realize v' ys) →
        ∀ (v : Empty → InvLimit S) (xs : Fin n → InvLimit S), ψ.Realize v xs := by
      intro n ψ hψ
      induction hψ with
      | of_isQF h =>
        intro hyp v xs
        obtain ⟨i0, hi0⟩ := hstab _ h v xs
        exact (hi0 i0 le_rfl).mp (hyp i0 _ _)
      | all h ih =>
        intro hyp v xs
        rw [BoundedFormula.realize_all]
        intro a
        apply ih
        intro i v' ys
        have := (BoundedFormula.realize_all.mp (hyp i v' (Fin.init ys))) (ys (Fin.last _))
        rwa [Fin.snoc_init_self] at this
    have := huniv φ hφ (fun i v' ys => by
      have h := hall i
      have ev : v' = default := Subsingleton.elim _ _
      have ey : ys = default := Subsingleton.elim _ _
      subst ev ey
      exact h) default default
    exact this
  · -- counterexample over the empty language
    let L0 : FirstOrder.Language.{u4, u3} := ⟨fun _ => PEmpty, fun _ => PEmpty⟩
    letI inst0 : ∀ M : Type, L0.Structure M := fun M =>
      { funMap := fun f => PEmpty.elim f, RelMap := fun r => PEmpty.elim r }
    let hom0 : ∀ {M N : Type} (f : M → N), L0.Hom M N := fun f =>
      { toFun := f, map_fun' := fun g => PEmpty.elim g, map_rel' := fun r => PEmpty.elim r }
    let S : DirectedInverseSystem L0 ℕ :=
      { obj := fun i => Option {n : ℕ // i ≤ n}
        instStruct := fun i => inst0 _
        map := fun i j h => hom0 (Option.map (fun x => ⟨x.1, le_trans h x.2⟩))
        map_id := fun i => Language.Hom.ext fun x => by cases x <;> rfl
        map_comp := fun i j k hij hjk => Language.Hom.ext fun x => by cases x <;> rfl }
    let ψ : L0.Sentence :=
      BoundedFormula.ex (BoundedFormula.ex (BoundedFormula.not
        (Term.bdEqual (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1)))))
    have hψ : ∀ (M : Type) [L0.Structure M], M ⊨ ψ ↔ ∃ a b : M, a ≠ b := by
      intro M _
      simp [ψ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Fin.snoc]
    have hnone : ∀ (x : InvLimit S) (i : ℕ), x.1 i = none := by
      intro x i
      rcases hx : x.1 i with _ | y
      · rfl
      · exfalso
        have hij : i ≤ y.1 + 1 := by have := y.2; omega
        have hc := x.2 hij
        have hv : Option.map Subtype.val ((S.map hij) (x.1 (y.1 + 1))) =
            Option.map Subtype.val (x.1 (y.1 + 1)) := by
          rcases x.1 (y.1 + 1) with _ | z <;> rfl
        rw [hc, hx] at hv
        rcases hz : x.1 (y.1 + 1) with _ | z
        · rw [hz] at hv
          simp at hv
        · rw [hz] at hv
          simp only [Option.map_some, Option.some.injEq] at hv
          have := z.2
          omega
    refine ⟨L0, ℕ, inferInstance, inferInstance, inferInstance, S, ψ,
      .ex (.ex (.of_isQF (BoundedFormula.IsQF.not (BoundedFormula.IsAtomic.equal _ _).isQF))),
      ⟨⟨fun _ => none, fun _ _ _ => rfl⟩⟩, fun i => ?_, ?_⟩
    · rw [hψ]
      exact ⟨none, some ⟨i, le_rfl⟩, by simp⟩
    · rw [hψ]
      rintro ⟨a, b, hab⟩
      apply hab
      apply Subtype.ext
      funext i
      rw [hnone a i, hnone b i]
