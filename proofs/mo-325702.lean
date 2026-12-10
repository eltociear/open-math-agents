import OMAStatements.S_mo_325702
import Mathlib

open OMA.S_mo_325702 in
/-- Segerberg correspondence via Acc-valuation and a transitivity valuation; fixed points by well-founded recursion. -/
theorem OMA.solution : type_of% @OMA.S_mo_325702.main := by
  have fix3 : ∀ (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop)),
      ConverselyWellFounded F → IsModalized F T →
        ∃ P : F.W → Prop,
          (∀ w, T P w ↔ P w) ∧
          ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w := by
    intro F T hwf hT
    let P : F.W → Prop := hwf.fix (C := fun _ => Prop)
      (fun w IH => T (fun u => ∀ hu : F.R w u, IH u hu) w)
    have hP : ∀ w, P w = T (fun u => ∀ hu : F.R w u, P u) w := by
      intro w
      exact hwf.fix_eq _ w
    refine ⟨P, ?_, ?_⟩
    · intro w
      rw [hP w]
      apply hT
      intro u hu
      exact ⟨fun h _ => h, fun h => h hu⟩
    · intro Q hQ w
      induction w using hwf.induction with
      | _ w IH =>
        rw [← hQ w, hP w]
        apply hT
        intro u hu
        rw [IH u hu]
        exact ⟨fun h _ => h, fun h => h hu⟩
  have seg : ∀ F : KripkeFrame,
      ValidOnFrame F lobAxiom ↔ (TransitiveFrame F ∧ ConverselyWellFounded F) := by
    intro F
    constructor
    · intro hv
      refine ⟨?_, ?_⟩
      · intro x y z hxy hyz
        have := hv (fun _ u => F.R x u ∧ ∀ v, F.R u v → F.R x v) x
        simp only [lobAxiom, Forces] at this
        have h2 := this (fun y' hxy' hbox => ⟨hxy', fun v hv' => (hbox v hv').1⟩) y hxy
        exact h2.2 z hyz
      · refine ⟨fun x => ?_⟩
        have := hv (fun _ u => Acc (fun u v : F.W => F.R v u) u) x
        simp only [lobAxiom, Forces] at this
        have h2 := this (fun y _ hbox => Acc.intro y (fun z hz => hbox z hz))
        exact Acc.intro x (fun z hz => h2 z hz)
    · rintro ⟨htr, hwf⟩ V w
      simp only [lobAxiom, Forces]
      intro h u hu
      induction u using hwf.induction with
      | _ u IH =>
        exact h u hu (fun v huv => IH v huv (htr _ _ _ hu huv))
  refine ⟨seg, ?_, fix3, ?_⟩
  · intro F hwf
    refine ⟨?_, ?_⟩
    · intro S hS
      obtain ⟨m, hm, hmin⟩ := hwf.has_min S hS
      exact ⟨m, hm, fun u hu huS => hmin u huS hu⟩
    · rintro ⟨f, hf⟩
      obtain ⟨m, ⟨n, rfl⟩, hmin⟩ := hwf.has_min (Set.range f) ⟨f 0, 0, rfl⟩
      exact hmin (f (n + 1)) ⟨n + 1, rfl⟩ (hf n)
  · intro F
    have hmod : IsModalized F (negBoxOp F) := by
      intro P Q w h
      unfold negBoxOp
      exact not_congr (forall_congr' fun u => imp_congr_right fun hu => h u hu)
    refine ⟨hmod, fun hv => ?_⟩
    obtain ⟨P, hP1, hP2⟩ := fix3 F _ ((seg F).1 hv).2 hmod
    refine ⟨P, hP1, hP2, fun w hw hPw => ?_⟩
    rw [← hP1 w] at hPw
    exact hPw (fun u hu => absurd hu (hw u))
