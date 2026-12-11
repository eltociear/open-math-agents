import OMAStatements.S_mse_2994725

open CategoryTheory CategoryTheory.Limits OMA.S_mse_2994725

universe u

namespace OMA.Sol_mse_2994725

theorem comp_eq_zero {A B C : GrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ g = 0 ↔ ∀ x, g.hom (f.hom x) = 1 := by
  constructor
  · intro h x
    exact congrArg (fun φ => φ.hom x) h
  · intro h
    exact GrpCat.ext h

theorem kernel_facts {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q} (h : IsKernelInclusion i q) :
    Function.Injective i.hom ∧ ∀ x, q.hom x = 1 → x ∈ i.hom.range := by
  obtain ⟨w, ⟨hl⟩⟩ := h
  refine ⟨?_, ?_⟩
  · have : Mono i := Fork.IsLimit.mono hl
    exact (GrpCat.mono_iff_injective i).mp this
  · intro x hx
    let N := q.hom.ker
    let j : GrpCat.of N ⟶ X := GrpCat.ofHom N.subtype
    have hj : j ≫ q = 0 := (comp_eq_zero _ _).mpr (fun y => y.2)
    let l := KernelFork.IsLimit.lift' hl j hj
    refine ⟨l.1.hom ⟨x, hx⟩, ?_⟩
    have := congrArg (fun φ => φ.hom ⟨x, hx⟩) l.2
    simpa [j] using this

theorem kernel_of_sub {X Q : GrpCat.{u}} (N : Subgroup X) (q : X ⟶ Q) (hN : q.hom.ker = N) :
    IsKernelInclusion (GrpCat.ofHom N.subtype : GrpCat.of N ⟶ X) q := by
  have hmem : ∀ y : X, q.hom y = 1 → y ∈ N := fun y hy => by
    rw [← hN]; exact MonoidHom.mem_ker.mpr hy
  have w : (GrpCat.ofHom N.subtype : GrpCat.of N ⟶ X) ≫ q = 0 :=
    (comp_eq_zero _ _).mpr (fun y => by
      have : (y : X) ∈ q.hom.ker := hN ▸ y.2
      exact MonoidHom.mem_ker.mp this)
  refine ⟨w, ⟨KernelFork.IsLimit.ofι _ w
    (fun {W} g hg => GrpCat.ofHom (g.hom.codRestrict N
      (fun y => hmem _ ((comp_eq_zero _ _).mp hg y)))) ?_ ?_⟩⟩
  · intro W g hg
    rfl
  · intro W g hg m hm
    apply GrpCat.ext
    intro y
    apply Subtype.ext
    have := congrArg (fun φ => φ.hom y) hm
    simpa using this

theorem isZero_of_subsingleton (G : GrpCat.{u}) [Subsingleton G] : IsZero G := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => GrpCat.ext fun x => ?_⟩⟩,
    fun Y => ⟨⟨⟨0⟩, fun f => GrpCat.ext fun x => Subsingleton.elim _ _⟩⟩⟩
  rw [Subsingleton.elim x 1, map_one]
  rfl

theorem subsingleton_of_isZero {G : GrpCat.{u}} (h : IsZero G) : Subsingleton G := by
  constructor
  intro a b
  have h1 : a = 1 := congrArg (fun φ => φ.hom a) (h.eq_of_src (𝟙 G) 0)
  have h2 : b = 1 := congrArg (fun φ => φ.hom b) (h.eq_of_src (𝟙 G) 0)
  rw [h1, h2]

theorem solvable_of_cat {X : GrpCat.{u}} (h : CategoricalSolvable AbelianQuotient X) :
    Group.IsSolvable X := by
  induction h with
  | zero hz =>
    haveI := subsingleton_of_isZero hz
    infer_instance
  | @extension K X Q i q hk hq hA hK ih =>
    obtain ⟨hinj, hker⟩ := kernel_facts hk
    obtain ⟨A, ⟨e⟩⟩ := hA
    haveI : Group.IsSolvable ((forget₂ CommGrpCat GrpCat).obj A) :=
      Group.isSolvable_of_comm (fun a b => mul_comm (G := A) a b)
    have hsurj : Function.Surjective e.hom.hom := fun y => ⟨e.inv.hom y, by
      have := congrArg (fun φ => φ.hom y) e.inv_hom_id
      simpa using this⟩
    haveI : Group.IsSolvable Q := Group.isSolvable_of_surjective hsurj
    exact Group.isSolvable_of_ker_le_range i.hom q.hom (fun x hx => hker x hx)

theorem map_subtype_derived (G : Type u) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype ≤ derivedSeries G (n + 1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype, derivedSeries_one]
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ G (n + 1), Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

theorem cat_of_derived : ∀ (n : ℕ) (G : GrpCat.{u}), derivedSeries G n = ⊥ →
    CategoricalSolvable AbelianQuotient G := by
  intro n
  induction n with
  | zero =>
    intro G h
    rw [derivedSeries_zero] at h
    apply CategoricalSolvable.zero
    have hall : ∀ x : G, x = 1 := fun x => by
      have : x ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top x
      exact Subgroup.mem_bot.mp this
    haveI : Subsingleton G := ⟨fun a b => (hall a).trans (hall b).symm⟩
    exact isZero_of_subsingleton G
  | succ n ih =>
    intro G h
    let K := GrpCat.of (commutator G)
    let Q := GrpCat.of (Abelianization G)
    let q : G ⟶ Q := GrpCat.ofHom Abelianization.of
    refine CategoricalSolvable.extension (GrpCat.ofHom (commutator G).subtype : K ⟶ G) q
      (kernel_of_sub _ q (Abelianization.ker_of (G := G))) ?_ ?_ (ih K ?_)
    · rw [GrpCat.epi_iff_surjective]
      exact QuotientGroup.mk'_surjective _
    · exact ⟨CommGrpCat.of (Abelianization G), ⟨Iso.refl _⟩⟩
    · have := map_subtype_derived G n
      rw [h] at this
      exact (Subgroup.map_eq_bot_iff_of_injective _ (Subgroup.subtype_injective _)).mp
        (le_bot_iff.mp this)

theorem cat_of_solvable (G : GrpCat.{u}) [hG : Group.IsSolvable G] :
    CategoricalSolvable AbelianQuotient G := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def G).mp hG
  exact cat_of_derived n G hn

theorem finite_of_probe {Q : GrpCat.{u}} (h : Finite (GroupProbe.{u} ⟶ Q)) : Finite Q := by
  refine Finite.of_injective
    (fun y : Q => (GrpCat.ofHom (FreeGroup.lift (fun _ => y)) : GroupProbe.{u} ⟶ Q)) ?_
  intro a b hab
  have := congrArg (fun φ => φ.hom (FreeGroup.of PUnit.unit)) hab
  simpa using this

theorem probe_finite {Q : GrpCat.{u}} [Finite Q] : Finite (GroupProbe.{u} ⟶ Q) := by
  refine Finite.of_injective (fun φ : GroupProbe.{u} ⟶ Q => φ.hom (FreeGroup.of PUnit.unit)) ?_
  intro a b hab
  apply GrpCat.ext
  intro x
  exact DFunLike.congr_fun (FreeGroup.ext_hom (f := a.hom) (g := b.hom) (fun t => by cases t; exact hab)) x

end OMA.Sol_mse_2994725

open OMA.Sol_mse_2994725 in
/-- Solvable groups are exactly iterated extensions by abelian quotients (using the
commutator subgroup and abelianization), and virtual solvability uses the normal core. -/
theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  refine ⟨⟨solvable_of_cat, fun h => cat_of_solvable X⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨K, Q, i, q, hk, hq, hfin, hK⟩
    obtain ⟨hinj, hker⟩ := kernel_facts hk
    obtain ⟨w, _⟩ := hk
    haveI := solvable_of_cat hK
    haveI : Finite Q := finite_of_probe hfin
    refine ⟨q.hom.ker, inferInstance, ?_⟩
    have : q.hom.ker = i.hom.range := le_antisymm (fun x hx => hker x hx) (by
      rintro _ ⟨y, rfl⟩
      exact (comp_eq_zero i q).mp w y)
    rw [this]
    exact Group.isSolvable_of_surjective i.hom.rangeRestrict_surjective
  · rintro ⟨H, hH, hsol⟩
    haveI := hsol
    let N := H.normalCore
    haveI : Group.IsSolvable N :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective H.normalCore_le)
    haveI : Finite (GrpCat.of (X ⧸ N)) := (inferInstance : Finite (X ⧸ N))
    refine ⟨GrpCat.of N, GrpCat.of (X ⧸ N), GrpCat.ofHom N.subtype,
      GrpCat.ofHom (QuotientGroup.mk' N),
      kernel_of_sub N _ (QuotientGroup.ker_mk' N), ?_, probe_finite, cat_of_solvable _⟩
    rw [GrpCat.epi_iff_surjective]
    exact QuotientGroup.mk'_surjective N
