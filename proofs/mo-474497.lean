import OMAStatements.S_mo_474497
import Mathlib

namespace OMA.P_mo_474497

/-- The homomorphism `(P → ZMod n) → H`, `a ↦ ∏ g x ^ a x`, for `H` of exponent dividing `n`. -/
noncomputable def homPow {P H : Type} [Fintype P] [CommGroup H] (n : ℕ) [NeZero n]
    (hH : ∀ h : H, h ^ n = 1) (g : P → H) : Multiplicative (P → ZMod n) →* H where
  toFun a := ∏ x, g x ^ (a.toAdd x).val
  map_one' := by simp
  map_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← pow_add, toAdd_mul, Pi.add_apply, ZMod.val_add, ← pow_eq_pow_mod _ (hH (g x))]

theorem homPow_single {P H : Type} [Fintype P] [DecidableEq P] [CommGroup H] (n : ℕ) [NeZero n]
    (hH : ∀ h : H, h ^ n = 1) (g : P → H) (y : P) :
    homPow n hH g (Multiplicative.ofAdd (Pi.single y 1)) = g y := by
  change ∏ x, g x ^ ((Pi.single y (1 : ZMod n) : P → ZMod n) x).val = g y
  rw [Finset.prod_eq_single y (fun x _ hx => by rw [Pi.single_eq_of_ne hx, ZMod.val_zero, pow_zero])
    (fun h => absurd (Finset.mem_univ y) h)]
  rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ (hH _), pow_one]

end OMA.P_mo_474497

open OMA.P_mo_474497 in
/-- Forward: characters dual to delta functions give `G → (Kˣ)^P`; backward: `Q ≅ (ℤ/n)^P` freely
on the Frobenius images, so any function on `P` extends to a character of `Q`. -/
theorem OMA.solution : type_of% @OMA.S_mo_474497.main := by
  intro K _ _ P _ G _ _ F
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Fintype K := Fintype.ofFinite K
  set n := Nat.card Kˣ with hn
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  have hK : ∀ k : Kˣ, k ^ n = 1 := fun k => pow_card_eq_one'
  have contIff : ∀ {Q : Type} (f : G → Q), @Continuous G Q _ ⊥ f ↔ ∀ s, IsOpen (f ⁻¹' s) := by
    intro Q f
    letI : TopologicalSpace Q := ⊥
    haveI : DiscreteTopology Q := ⟨rfl⟩
    exact ⟨fun h s => h.isOpen_preimage s (isOpen_discrete s),
      fun h => continuous_def.mpr fun s _ => h s⟩
  constructor
  · intro hsurj
    obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Kˣ)
    choose χ hχ using fun y : P => hsurj (Pi.mulSingle y ζ)
    let π : G →* (P → Kˣ) := MonoidHom.pi (fun y => (χ y).val)
    have hπF : ∀ x, π (F x) = Pi.mulSingle x ζ := by
      intro x; funext y
      have := congrFun (hχ y) x
      exact this.trans (Pi.mulSingle_comm _ _ _)
    have hcl : Subgroup.closure (Set.range (π ∘ F)) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      rw [← Finset.univ_prod_mulSingle q]
      refine Subgroup.prod_mem _ fun y _ => ?_
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hζ (q y))
      rw [← hk, Pi.mulSingle_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range.mpr ⟨y, by simp [hπF]⟩)) k
    have hcont : @Continuous G (P → Kˣ) _ ⊥ π := by
      rw [contIff]
      intro s
      letI : TopologicalSpace Kˣ := ⊥
      haveI : DiscreteTopology Kˣ := ⟨rfl⟩
      have : Continuous (π : G → P → Kˣ) := continuous_pi fun y => by exact (χ y).property
      exact this.isOpen_preimage s (isOpen_discrete s)
    refine ⟨P → Kˣ, inferInstance, inferInstance, by rw [Nat.card_fun], ?_, π, hcont, ?_, hcl⟩
    · exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g => funext fun y => by simp
    · intro q
      have hq : q ∈ Subgroup.closure (Set.range (π ∘ F)) := hcl ▸ Subgroup.mem_top q
      have hle : Subgroup.closure (Set.range (π ∘ F)) ≤ π.range := by
        rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩; exact ⟨F x, rfl⟩
      exact hle hq
  · rintro ⟨Q, grp, hfin, hcard, hexp, π, hcont, hsurj, hcl⟩ t
    letI := grp
    have : Fintype Q := Fintype.ofFinite Q
    have hQ : ∀ q : Q, q ^ n = 1 := by
      intro q
      obtain ⟨c, hc⟩ := hexp
      rw [hn, hc, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    let f := homPow n hQ (fun x => π (F x))
    have hfs : Function.Surjective f := by
      intro q
      have hq : q ∈ Subgroup.closure (Set.range (π ∘ F)) := hcl ▸ Subgroup.mem_top q
      have hle : Subgroup.closure (Set.range (π ∘ F)) ≤ f.range := by
        rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩
        exact ⟨Multiplicative.ofAdd (Pi.single x 1), homPow_single n hQ _ x⟩
      exact hle hq
    have hfb : Function.Bijective f := hfs.bijective_of_nat_card_le (by
      rw [hcard, Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun,
        ZMod.card, Nat.card_eq_fintype_card (α := P)])
    let e := MulEquiv.ofBijective f hfb
    let ψ : Q →* Kˣ := (homPow n hK t).comp e.symm.toMonoidHom
    have hπ' : ∀ s, IsOpen (π ⁻¹' s) := (contIff π).mp hcont
    refine ⟨⟨ψ.comp π, ?_⟩, ?_⟩
    · rw [contIff]; intro s; exact hπ' (ψ ⁻¹' s)
    · funext x
      change ψ (π (F x)) = t x
      have h1 : e.symm (π (F x)) = Multiplicative.ofAdd (Pi.single x 1) := by
        rw [MulEquiv.symm_apply_eq]; exact (homPow_single n hQ (fun x => π (F x)) x).symm
      change homPow n hK t (e.symm (π (F x))) = t x
      rw [h1, homPow_single]
