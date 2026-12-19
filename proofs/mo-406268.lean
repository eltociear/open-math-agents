import OMAStatements.S_mo_406268
import Mathlib
namespace OMA.P_mo_406268
theorem descend {T M : Type} [TopologicalSpace T] [TopologicalSpace M]
    (q : T → M) (hq : Topology.IsQuotientMap q) (a : T ≃ₜ T)
    (ha : ∀ x y, q x = q y ↔ q (a x) = q (a y)) :
    ∃ g : M ≃ₜ M, ∀ x, g (q x) = q (a x) := by
  let Q : C(T, M) := ⟨q, hq.continuous⟩
  have hQ : Topology.IsQuotientMap ⇑Q := hq
  let F : C(T, M) := ⟨fun x => q (a x), hq.continuous.comp a.continuous⟩
  let G : C(T, M) := ⟨fun x => q (a.symm x), hq.continuous.comp a.symm.continuous⟩
  have hF : Function.FactorsThrough F Q := fun x y h => (ha x y).mp h
  have hG : Function.FactorsThrough G Q := fun x y h => by
    show q (a.symm x) = q (a.symm y)
    have h2 : q x = q y := h; rw [ha (a.symm x) (a.symm y), a.apply_symm_apply, a.apply_symm_apply]; exact h2
  let f := hQ.lift F hF
  let g := hQ.lift G hG
  have hf : ∀ x, f (q x) = q (a x) := fun x =>
    congrArg (fun c : C(T, M) => c x) (hQ.lift_comp F hF)
  have hg : ∀ x, g (q x) = q (a.symm x) := fun x =>
    congrArg (fun c : C(T, M) => c x) (hQ.lift_comp G hG)
  refine ⟨⟨⟨f, g, ?_, ?_⟩, f.continuous, g.continuous⟩, hf⟩
  · intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    show g (f (q x)) = q x
    rw [hf, hg, a.symm_apply_apply]
  · intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    show f (g (q x)) = q x
    rw [hg, hf, a.apply_symm_apply]
end OMA.P_mo_406268
/-- Descend a along the quotient map to g; g is periodic, and if g were null-homotopic the
conjugate isometry would be the identity, forcing g = id and contradicting that a moves flag i to flag j. -/
theorem OMA.solution : type_of% @OMA.S_mo_406268.main := by
  intro T M F K _ _ q hq a ha n hn hper flag hflag i j hij hfl pl iso null realizes trivial
    hpl hgeo hconj hmostow hreal htriv
  obtain ⟨g, hg⟩ := OMA.P_mo_406268.descend q hq a ha
  have hsemi : Function.Semiconj q a g := fun x => (hg x).symm
  have hgn : ∀ y, (⇑g)^[n] y = y := by
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    rw [← (hsemi.iterate_right n) x, hper]
  have hnull : ¬ null g := by
    intro hN
    obtain ⟨b, h, hiso, hbh⟩ := hgeo g (hpl g hg) ⟨n, hn, hgn⟩
    have hid := hmostow h hiso (hconj g b h hN hbh)
    have gid : ∀ y, g y = y := fun y => b.injective (by rw [hbh, hid])
    apply hij
    apply hflag
    show q (flag i) = q (flag j)
    rw [← hfl, ← hg, gid]
  obtain ⟨k, hk⟩ := hreal g
  exact ⟨g, k, hg, hgn, hnull, hk, fun ht => hnull (htriv k g hk ht)⟩
