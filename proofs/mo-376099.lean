import OMAStatements.S_mo_376099
import Mathlib
open OMA.S_mo_376099 in
/-- Fiber product: build the mediating map componentwise and use projections for uniqueness; no pullback of det: (1,0),(0,1) would both lift to P, but det vanishes on the image of P. -/
theorem OMA.solution : type_of% @OMA.S_mo_376099.main := by
  have wext : ∀ {R : Type} [CommRing R] {A B : Lie2Alg R} {f g : WeakMor A B},
      f.f0 = g.f0 → f.f1 = g.f1 → f.f2 = g.f2 → f = g := by
    intro R _ A B f g h0 h1 h2
    cases f; cases g; cases h0; cases h1; cases h2; rfl
  refine ⟨?_, ?_⟩
  · intro R _ A B C a b ha hb
    have ha' : ∀ x y, a.f2 x y = 0 := fun x y => by rw [show a.f2 = 0 from ha]; rfl
    have hb' : ∀ x y, b.f2 x y = 0 := fun x y => by rw [show b.f2 = 0 from hb]; rfl
    have key : ∀ (X : Lie2Alg R) (f : WeakMor X A) (g : WeakMor X B), a.comp f = b.comp g →
        ∃ u : WeakMor X (fiberProduct a b ha hb),
          (fiberProductFst a b ha hb).comp u = f ∧ (fiberProductSnd a b ha hb).comp u = g ∧
          (f.IsStrict → g.IsStrict → u.IsStrict) ∧
          ∀ u' : WeakMor X (fiberProduct a b ha hb),
            (fiberProductFst a b ha hb).comp u' = f → (fiberProductSnd a b ha hb).comp u' = g →
            u' = u := by
      intro X f g hfg
      have h0 : ∀ x, a.f0 (f.f0 x) = b.f0 (g.f0 x) := fun x => congrArg (fun m => m.f0 x) hfg
      have h1 : ∀ h, a.f1 (f.f1 h) = b.f1 (g.f1 h) := fun h => congrArg (fun m => m.f1 h) hfg
      have h2 : ∀ x y, a.f1 (f.f2 x y) = b.f1 (g.f2 x y) := fun x y => by
        have := congrArg (fun m => m.f2 x y) hfg
        change a.f1 (f.f2 x y) + a.f2 (f.f0 x) (f.f0 y) = b.f1 (g.f2 x y) + b.f2 (g.f0 x) (g.f0 y)
          at this
        rwa [ha', hb', add_zero, add_zero] at this
      let u0 : X.V0 →ₗ[R] (fiberProduct a b ha hb).V0 :=
        (f.f0.prod g.f0).codRestrict (fiberProductSub0 a b) (fun x => by
          change a.f0 (f.f0 x) - b.f0 (g.f0 x) = 0
          exact sub_eq_zero.2 (h0 x))
      let u1 : X.V1 →ₗ[R] (fiberProduct a b ha hb).V1 :=
        (f.f1.prod g.f1).codRestrict (fiberProductSub1 a b) (fun h => by
          change a.f1 (f.f1 h) - b.f1 (g.f1 h) = 0
          exact sub_eq_zero.2 (h1 h))
      let u2 : X.V0 →ₗ[R] X.V0 →ₗ[R] (fiberProduct a b ha hb).V1 :=
        LinearMap.mk₂ R (fun x y => (⟨(f.f2 x y, g.f2 x y), by
            change a.f1 (f.f2 x y) - b.f1 (g.f2 x y) = 0
            exact sub_eq_zero.2 (h2 x y)⟩ : fiberProductSub1 a b))
          (fun x₁ x₂ y => Subtype.ext (Prod.ext (LinearMap.map_add₂ f.f2 x₁ x₂ y)
            (LinearMap.map_add₂ g.f2 x₁ x₂ y)))
          (fun r x y => Subtype.ext (Prod.ext (LinearMap.map_smul₂ f.f2 r x y)
            (LinearMap.map_smul₂ g.f2 r x y)))
          (fun x y₁ y₂ => Subtype.ext (Prod.ext (map_add (f.f2 x) y₁ y₂) (map_add (g.f2 x) y₁ y₂)))
          (fun r x y => Subtype.ext (Prod.ext (map_smul (f.f2 x) r y) (map_smul (g.f2 x) r y)))
      let u : WeakMor X (fiberProduct a b ha hb) :=
        { f0 := u0, f1 := u1, f2 := u2
          f2_self := fun x => Subtype.ext (Prod.ext (f.f2_self x) (g.f2_self x))
          comm_d := fun h => Subtype.ext (Prod.ext (f.comm_d h) (g.comm_d h))
          map_l20 := fun x y => Subtype.ext (Prod.ext (f.map_l20 x y) (g.map_l20 x y))
          map_l21 := fun x h => Subtype.ext (Prod.ext (f.map_l21 x h) (g.map_l21 x h))
          map_l3 := fun x y z => Subtype.ext (Prod.ext (f.map_l3 x y z) (g.map_l3 x y z)) }
      refine ⟨u, ?_, ?_, ?_, ?_⟩
      · exact wext (LinearMap.ext fun x => rfl) (LinearMap.ext fun x => rfl)
          (LinearMap.ext fun x => LinearMap.ext fun y => add_zero _)
      · exact wext (LinearMap.ext fun x => rfl) (LinearMap.ext fun x => rfl)
          (LinearMap.ext fun x => LinearMap.ext fun y => add_zero _)
      · intro hf hg
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        apply Subtype.ext; apply Prod.ext
        · exact congrArg (fun m => m x y) (show f.f2 = 0 from hf)
        · exact congrArg (fun m => m x y) (show g.f2 = 0 from hg)
      · intro u' hA hB
        apply wext
        · apply LinearMap.ext; intro x; apply Subtype.ext; apply Prod.ext
          · exact congrArg (fun m => m.f0 x) hA
          · exact congrArg (fun m => m.f0 x) hB
        · apply LinearMap.ext; intro x; apply Subtype.ext; apply Prod.ext
          · exact congrArg (fun m => m.f1 x) hA
          · exact congrArg (fun m => m.f1 x) hB
        · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
          apply Subtype.ext; apply Prod.ext
          · exact (add_zero _).symm.trans (congrArg (fun m => m.f2 x y) hA)
          · exact (add_zero _).symm.trans (congrArg (fun m => m.f2 x y) hB)
    refine ⟨⟨?_, fun X f g hfg => ?_⟩, fun {X} f g hfg hf hg => ?_⟩
    · apply wext
      · apply LinearMap.ext; intro x
        exact sub_eq_zero.1 x.2
      · apply LinearMap.ext; intro h
        exact sub_eq_zero.1 h.2
      · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        change a.f1 0 + a.f2 x.1.1 y.1.1 = b.f1 0 + b.f2 x.1.2 y.1.2
        rw [ha', hb', map_zero, map_zero]
    · obtain ⟨u, hu1, hu2, -, huniq⟩ := key X f g hfg
      exact ⟨u, ⟨hu1, hu2⟩, fun u' ⟨h1, h2⟩ => huniq u' h1 h2⟩
    · obtain ⟨u, hu1, hu2, hs, huniq⟩ := key X f g hfg
      exact ⟨u, ⟨hs hf hg, hu1, hu2⟩, fun u' ⟨_, h1, h2⟩ => huniq u' h1 h2⟩
  · intro R _ _ ⟨P, pA, pB, hcomm, huniv⟩
    let X : Lie2Alg R := abelianLie2Alg R R PUnit
    let mk : (R →ₗ[R] R × R) → WeakMor X (abelianLie2Alg R (R × R) PUnit) := fun φ =>
      { f0 := φ, f1 := 0, f2 := 0
        f2_self := fun _ => rfl
        comm_d := fun _ => (map_zero φ).symm
        map_l20 := fun _ _ => (show φ 0 - 0 = (0 : R × R) by rw [map_zero, sub_zero])
        map_l21 := fun _ _ => rfl
        map_l3 := fun _ _ _ => rfl }
    let g0 : WeakMor X (abelianLie2Alg R PUnit PUnit) :=
      { f0 := 0, f1 := 0, f2 := 0
        f2_self := fun _ => rfl
        comm_d := fun _ => rfl
        map_l20 := fun _ _ => rfl
        map_l21 := fun _ _ => rfl
        map_l3 := fun _ _ _ => rfl }
    have lift : ∀ v : R × R, (∀ r s : R, (r • v).1 * (s • v).2 - (r • v).2 * (s • v).1 = 0) →
        ∃ p : P.V0, pA.f0 p = v := by
      intro v hv
      have hfg : (detWeakMor R).comp (mk (LinearMap.toSpanSingleton R (R × R) v)) =
          (zeroWeakMor R).comp g0 := by
        apply wext
        · apply LinearMap.ext; intro x; rfl
        · apply LinearMap.ext; intro x; rfl
        · refine LinearMap.ext fun (x : R) => LinearMap.ext fun (y : R) => ?_
          change (0 : R) + ((x • v).1 * (y • v).2 - (x • v).2 * (y • v).1) = 0 + 0
          rw [zero_add, zero_add]; exact hv x y
      obtain ⟨u, ⟨hu, -⟩, -⟩ := huniv X _ g0 hfg
      refine ⟨u.f0 (1 : R), ?_⟩
      have := congrArg (fun m => m.f0 (1 : R)) hu
      exact this.trans (one_smul R v)
    obtain ⟨p, hp⟩ := lift (1, 0) (fun r s => by simp)
    obtain ⟨q, hq⟩ := lift (0, 1) (fun r s => by simp)
    have := congrArg (fun m => m.f2 p q) hcomm
    change (0 : R) + ((pA.f0 p).1 * (pA.f0 q).2 - (pA.f0 p).2 * (pA.f0 q).1) = 0 + 0 at this
    rw [hp, hq] at this
    simp at this
